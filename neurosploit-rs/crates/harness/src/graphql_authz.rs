//! GraphQL field-level authorization (object-level BOLA / IDOR) pass.
//!
//! The REST authz-matrix sweeps method + path templates, so every GraphQL
//! operation collapses to a single POST path and a cross-tenant object read
//! through a GraphQL query argument is never exercised. This pass closes that
//! gap. It introspects the schema, finds object-returning root queries that
//! take an id-shaped argument, and for each pair of identities issues the SAME
//! authenticated query -- once as the owning identity and once as a
//! should-be-denied identity -- carrying the owner's real known_id. The two
//! exchanges feed the existing IdorValidator (CWE-639) unchanged, so the
//! deterministic judgment, CVSS grading and assurance bundle all apply.
//!
//! GraphQL answers HTTP 200 even for a denial, so a thin adapter maps the body
//! to a synthetic status: a non-null data object becomes 200 with the object,
//! an authorization error becomes 403, a null / not-found becomes 404. The
//! judgment is then identical to the REST BOLA path.

use crate::creds::{Creds, Identity, Tier};
use crate::scope::{Action, ScopePolicy};
use crate::types::Finding;
use crate::validation::{Evidence, Exchange};
use serde_json::Value;
use std::future::Future;

/// One argument of a root query field.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct GqlArg {
    pub name: String,
    pub type_name: String,
    pub kind: String,
}

/// A root query field with its arguments and its (unwrapped) return type.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct QueryField {
    pub name: String,
    pub args: Vec<GqlArg>,
    pub ret_type: String,
    pub ret_kind: String,
}

/// A root query that returns an object and is keyed by an id-shaped argument:
/// a broken-object-level-authorization candidate.
#[derive(Debug, Clone, PartialEq)]
pub struct AuthzTarget {
    pub field: String,
    pub id_arg: String,
    pub id_arg_scalar: String,
    pub ret_type: String,
}

/// Walk NON_NULL / LIST wrappers down to the innermost named type.
/// Returns (name, kind) of that inner type.
fn unwrap_type(t: &Value) -> (String, String) {
    let mut cur = t;
    loop {
        let kind = cur.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        let name = cur.get("name").and_then(|v| v.as_str()).unwrap_or("");
        if kind == "NON_NULL" || kind == "LIST" {
            if let Some(of) = cur.get("ofType") {
                if !of.is_null() {
                    cur = of;
                    continue;
                }
            }
        }
        return (name.to_string(), kind.to_string());
    }
}

/// Parse the root Query type's fields from a full introspection response
/// (the shape produced by graphql_probe::introspection_full_command).
pub fn parse_query_fields(introspection_json: &str) -> Vec<QueryField> {
    let Ok(val) = serde_json::from_str::<Value>(introspection_json) else {
        return Vec::new();
    };
    let Some(schema) = val.get("data").and_then(|d| d.get("__schema")) else {
        return Vec::new();
    };
    let query_type_name = schema
        .get("queryType")
        .and_then(|q| q.get("name"))
        .and_then(|n| n.as_str())
        .unwrap_or("Query");
    let Some(types) = schema.get("types").and_then(|t| t.as_array()) else {
        return Vec::new();
    };
    let Some(qt) = types
        .iter()
        .find(|t| t.get("name").and_then(|n| n.as_str()) == Some(query_type_name))
    else {
        return Vec::new();
    };
    let Some(fields) = qt.get("fields").and_then(|f| f.as_array()) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for f in fields {
        let name = f.get("name").and_then(|n| n.as_str()).unwrap_or("").to_string();
        if name.is_empty() || name.starts_with("__") {
            continue;
        }
        let (ret_type, ret_kind) = f.get("type").map(unwrap_type).unwrap_or_default();
        let mut args = Vec::new();
        if let Some(arr) = f.get("args").and_then(|a| a.as_array()) {
            for a in arr {
                let an = a.get("name").and_then(|n| n.as_str()).unwrap_or("").to_string();
                let (tn, tk) = a.get("type").map(unwrap_type).unwrap_or_default();
                args.push(GqlArg { name: an, type_name: tn, kind: tk });
            }
        }
        out.push(QueryField { name, args, ret_type, ret_kind });
    }
    out
}

/// Does this argument select a single object by its identity?
fn is_id_arg(a: &GqlArg) -> bool {
    let n = a.name.to_lowercase();
    let t = a.type_name.to_uppercase();
    n == "id" || n.ends_with("id") || n.ends_with("_id") || t == "ID" || t == "UUID" || t == "GUID"
}

/// Object-returning root queries keyed by an id-shaped argument.
pub fn object_id_targets(fields: &[QueryField]) -> Vec<AuthzTarget> {
    let mut out = Vec::new();
    for f in fields {
        if f.ret_kind != "OBJECT" && f.ret_kind != "INTERFACE" {
            continue;
        }
        if let Some(a) = f.args.iter().find(|a| is_id_arg(a)) {
            out.push(AuthzTarget {
                field: f.name.clone(),
                id_arg: a.name.clone(),
                id_arg_scalar: a.type_name.clone(),
                ret_type: f.ret_type.clone(),
            });
        }
    }
    out
}

/// Scalar / enum leaf fields of a type, as a selection set. Fields that take
/// arguments are skipped (they cannot be selected without values). Always
/// returns at least __typename so the query is valid.
pub fn scalar_selection(introspection_json: &str, type_name: &str, max: usize) -> Vec<String> {
    let fallback = || vec!["__typename".to_string()];
    let Ok(val) = serde_json::from_str::<Value>(introspection_json) else {
        return fallback();
    };
    let Some(types) = val
        .get("data")
        .and_then(|d| d.get("__schema"))
        .and_then(|s| s.get("types"))
        .and_then(|t| t.as_array())
    else {
        return fallback();
    };
    let Some(ot) = types
        .iter()
        .find(|t| t.get("name").and_then(|n| n.as_str()) == Some(type_name))
    else {
        return fallback();
    };
    let mut sel = Vec::new();
    if let Some(fs) = ot.get("fields").and_then(|f| f.as_array()) {
        for f in fs {
            if sel.len() >= max {
                break;
            }
            let nm = f.get("name").and_then(|n| n.as_str()).unwrap_or("");
            let no_args = f
                .get("args")
                .and_then(|a| a.as_array())
                .map(|a| a.is_empty())
                .unwrap_or(true);
            let (_t, k) = f.get("type").map(unwrap_type).unwrap_or_default();
            if no_args && (k == "SCALAR" || k == "ENUM") && !nm.is_empty() && !nm.starts_with("__") {
                sel.push(nm.to_string());
            }
        }
    }
    if sel.is_empty() {
        return fallback();
    }
    sel
}

/// Render an id argument value as a GraphQL literal: an integer scalar is
/// emitted bare, anything else is a quoted, escaped string (ID accepts both).
fn id_literal(scalar: &str, value: &str) -> String {
    let s = scalar.to_uppercase();
    let numeric = matches!(s.as_str(), "INT" | "LONG" | "FLOAT" | "BIGINT")
        && !value.is_empty()
        && value.chars().all(|c| c.is_ascii_digit() || c == '-' || c == '.');
    if numeric {
        value.to_string()
    } else {
        format!("\"{}\"", value.replace('\\', "\\\\").replace('"', "\\\""))
    }
}

/// Build the JSON request body for a single-object query.
pub fn build_query_body(
    field: &str,
    id_arg: &str,
    id_scalar: &str,
    id_value: &str,
    selection: &[String],
) -> String {
    let mut sel = if selection.is_empty() {
        String::new()
    } else {
        selection.join(" ")
    };
    if !sel.is_empty() {
        sel.push(' ');
    }
    sel.push_str("__typename");
    let lit = id_literal(id_scalar, id_value);
    let query = format!("query {{ {field}({id_arg}: {lit}) {{ {sel} }} }}");
    serde_json::json!({ "query": query }).to_string()
}

/// How a GraphQL endpoint answered a single-object query.
#[derive(Debug, Clone, PartialEq)]
pub enum GqlOutcome {
    /// The object was returned (data.<field> is a non-null object).
    Served(String),
    /// An authorization error was raised.
    Denied,
    /// Null data with no authz error: not found, or silently withheld.
    NotFound,
}

/// Does the errors array carry an authorization refusal?
fn is_authz_error(errors: &Value) -> bool {
    let Some(arr) = errors.as_array() else {
        return false;
    };
    const SIGNS: [&str; 10] = [
        "forbidden",
        "unauthorized",
        "unauthenticated",
        "not authorized",
        "access denied",
        "permission",
        "must be logged",
        "authentication",
        "not allowed",
        "denied",
    ];
    for e in arr {
        let msg = e.get("message").and_then(|m| m.as_str()).unwrap_or("").to_lowercase();
        let code = e
            .get("extensions")
            .and_then(|x| x.get("code"))
            .and_then(|c| c.as_str())
            .unwrap_or("")
            .to_lowercase();
        let hay = format!("{msg} {code}");
        if SIGNS.iter().any(|k| hay.contains(k)) {
            return true;
        }
    }
    false
}

/// Classify a raw GraphQL response body for one query field.
pub fn classify_graphql(raw_body: &str, field: &str) -> GqlOutcome {
    let Ok(val) = serde_json::from_str::<Value>(raw_body) else {
        return GqlOutcome::NotFound;
    };
    if let Some(errs) = val.get("errors") {
        if is_authz_error(errs) {
            return GqlOutcome::Denied;
        }
    }
    let node = val.get("data").and_then(|d| d.get(field));
    match node {
        Some(n) if !n.is_null() => GqlOutcome::Served(n.to_string()),
        _ => GqlOutcome::NotFound,
    }
}

/// Re-interpret a raw HTTP exchange (status 200 + GraphQL JSON) as a synthetic
/// REST-shaped exchange the BOLA judgment can read directly.
pub fn graphql_exchange(method: &str, url: &str, identity: &str, raw: &Exchange, field: &str) -> Exchange {
    if raw.status == 401 || raw.status == 403 {
        return Exchange {
            method: method.into(),
            url: url.into(),
            status: raw.status,
            body: raw.body.clone(),
            content_type: "application/json".into(),
            identity: identity.into(),
            provenance: "wire:harness".into(),
            elapsed_ms: raw.elapsed_ms,
            ..Default::default()
        };
    }
    let (status, body) = match classify_graphql(&raw.body, field) {
        GqlOutcome::Served(obj) => (200u16, obj),
        GqlOutcome::Denied => (403u16, raw.body.clone()),
        GqlOutcome::NotFound => (404u16, raw.body.clone()),
    };
    Exchange {
        method: method.into(),
        url: url.into(),
        status,
        body,
        content_type: "application/json".into(),
        identity: identity.into(),
        provenance: "wire:harness".into(),
        elapsed_ms: raw.elapsed_ms,
        ..Default::default()
    }
}

/// Request headers for an identity: JSON content type plus its one auth header.
fn gql_headers(id: &Identity) -> Vec<(String, String)> {
    let mut h = vec![
        ("Content-Type".to_string(), "application/json".to_string()),
        ("Accept".to_string(), "application/json".to_string()),
    ];
    if let Some(line) = id.header_line() {
        if let Some((k, v)) = line.split_once(':') {
            h.push((k.trim().to_string(), v.trim().to_string()));
        }
    }
    h
}

/// Synthesize the candidate finding (the verdict comes from validation::apply).
fn synth_finding(url: &str, target: &AuthzTarget, owner: &str, attacker: &str) -> Finding {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    (target.field.clone(), owner.to_string(), attacker.to_string()).hash(&mut hasher);
    Finding {
        id: format!("gqlbola-{:x}", hasher.finish()),
        agent: "graphql-authz".into(),
        title: format!(
            "Broken object-level authorization: GraphQL query {} returns another identity's object",
            target.field
        ),
        cwe: "639".into(),
        endpoint: url.into(),
        owasp: "A01:2025-Broken Access Control".into(),
        stage: "privesc".into(),
        exploitability: "moderate".into(),
        ..Default::default()
    }
}

/// How many identities carry a known_id -- the minimum the BOLA pass needs.
pub fn bola_ready(creds: &Creds) -> bool {
    creds.roles.iter().filter(|r| !r.known_id.is_empty()).count() >= 2
}

/// Run the GraphQL object-level authorization pass against one endpoint.
///
/// For each object-returning query keyed by an id, and each owner identity that
/// declares a known_id, issue the query as the owner (baseline) and then as
/// every other non-admin identity (attacker) using the owner's id. A served
/// object to the attacker is a cross-identity BOLA. The send closure is the
/// only IO seam; the pipeline passes a reqwest-backed POST.
pub async fn run_pass<F, Fut>(
    schema_json: &str,
    url: &str,
    creds: &Creds,
    scope: &ScopePolicy,
    max_requests: usize,
    send: F,
) -> Vec<Finding>
where
    F: Fn(String, String, Vec<(String, String)>, String) -> Fut,
    Fut: Future<Output = Exchange>,
{
    let mut out = Vec::new();
    if !bola_ready(creds) {
        return out;
    }
    if !scope.check(url, Action::Probe).allowed() {
        return out;
    }
    let targets = object_id_targets(&parse_query_fields(schema_json));
    if targets.is_empty() {
        return out;
    }
    let owners: Vec<&Identity> = creds.roles.iter().filter(|r| !r.known_id.is_empty()).collect();
    let mut budget = max_requests;

    for target in &targets {
        let sel = scalar_selection(schema_json, &target.ret_type, 6);
        for owner in &owners {
            if budget == 0 {
                break;
            }
            let body = build_query_body(&target.field, &target.id_arg, &target.id_arg_scalar, &owner.known_id, &sel);
            budget -= 1;
            let owner_raw = send("POST".into(), url.into(), gql_headers(owner), body.clone()).await;
            let owner_ex = graphql_exchange("POST", url, &owner.name, &owner_raw, &target.field);
            // The owner must be able to read its own object, else there is no
            // resource to compare against (bad credential or stale known_id).
            if owner_ex.status != 200 {
                continue;
            }
            for attacker in creds.roles.iter() {
                if budget == 0 {
                    break;
                }
                if attacker.name == owner.name {
                    continue;
                }
                // The admin legitimately reads every object -- not a finding.
                if attacker.tier_kind() == Tier::High {
                    continue;
                }
                budget -= 1;
                let atk_raw = send("POST".into(), url.into(), gql_headers(attacker), body.clone()).await;
                let atk_ex = graphql_exchange("POST", url, &attacker.name, &atk_raw, &target.field);
                let ev = Evidence {
                    identity_a: Some(owner_ex.clone()),
                    identity_b: Some(atk_ex),
                    ..Default::default()
                };
                let mut f = synth_finding(url, target, &owner.name, &attacker.name);
                let verdict = crate::validation::apply(&mut f, Some(&ev));
                if !matches!(verdict, crate::validation::Verdict::Rejected(_)) {
                    f.evidence = verdict.reason().to_string();
                    out.push(f);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const SCHEMA: &str = r#"{"data":{"__schema":{"queryType":{"name":"Query"},"types":[
        {"name":"Query","fields":[
            {"name":"submission","args":[{"name":"id","type":{"kind":"NON_NULL","name":null,"ofType":{"kind":"SCALAR","name":"ID","ofType":null}}}],"type":{"kind":"OBJECT","name":"Submission","ofType":null}},
            {"name":"me","args":[],"type":{"kind":"OBJECT","name":"Viewer","ofType":null}},
            {"name":"submissions","args":[],"type":{"kind":"LIST","name":null,"ofType":{"kind":"OBJECT","name":"Submission","ofType":null}}}
        ]},
        {"name":"Submission","fields":[
            {"name":"id","args":[],"type":{"kind":"SCALAR","name":"ID","ofType":null}},
            {"name":"title","args":[],"type":{"kind":"SCALAR","name":"String","ofType":null}},
            {"name":"secretNote","args":[],"type":{"kind":"SCALAR","name":"String","ofType":null}},
            {"name":"owner","args":[],"type":{"kind":"OBJECT","name":"Viewer","ofType":null}}
        ]}
    ]}}}"#;

    fn two_tenants() -> Creds {
        Creds {
            roles: vec![
                Identity { name: "tenantB".into(), header: "Authorization: Bearer BBB".into(), tier: "tenant".into(), known_id: "1".into(), ..Default::default() },
                Identity { name: "tenantA".into(), header: "Authorization: Bearer AAA".into(), tier: "tenant".into(), known_id: "2".into(), ..Default::default() },
            ],
            ..Default::default()
        }
    }

    fn open_scope() -> ScopePolicy {
        ScopePolicy::from_yaml("hard:\n  - nexus.sab.local\n")
    }

    fn raw(body: &str) -> Exchange {
        Exchange { status: 200, body: body.into(), ..Default::default() }
    }

    #[test]
    fn target_is_object_query_with_id_arg() {
        let fields = parse_query_fields(SCHEMA);
        let targets = object_id_targets(&fields);
        assert_eq!(targets.len(), 1, "only submission(id) qualifies, not me (no id) or submissions (list)");
        let t = &targets[0];
        assert_eq!(t.field, "submission");
        assert_eq!(t.id_arg, "id");
        assert_eq!(t.id_arg_scalar, "ID");
        assert_eq!(t.ret_type, "Submission");
    }

    #[test]
    fn selection_is_the_objects_scalars() {
        let sel = scalar_selection(SCHEMA, "Submission", 6);
        assert!(sel.contains(&"id".to_string()));
        assert!(sel.contains(&"title".to_string()));
        assert!(sel.contains(&"secretNote".to_string()));
        assert!(!sel.contains(&"owner".to_string()), "owner is an object, not a scalar leaf");
    }

    #[test]
    fn body_quotes_id_and_selects_scalars() {
        let body = build_query_body("submission", "id", "ID", "1", &["id".into(), "title".into()]);
        let v: Value = serde_json::from_str(&body).unwrap();
        let q = v.get("query").unwrap().as_str().unwrap();
        assert!(q.contains("submission(id: \"1\")"), "{q}");
        assert!(q.contains("id title __typename"), "{q}");
    }

    #[test]
    fn integer_id_is_unquoted() {
        let body = build_query_body("submission", "id", "Int", "42", &["id".into()]);
        let v: Value = serde_json::from_str(&body).unwrap();
        let q = v.get("query").unwrap().as_str().unwrap();
        assert!(q.contains("submission(id: 42)"), "{q}");
    }

    #[test]
    fn classify_served_denied_notfound() {
        let served = classify_graphql(r#"{"data":{"submission":{"id":"1","title":"X"}}}"#, "submission");
        assert!(matches!(served, GqlOutcome::Served(_)));
        let denied = classify_graphql(r#"{"errors":[{"message":"Forbidden","extensions":{"code":"FORBIDDEN"}}],"data":{"submission":null}}"#, "submission");
        assert_eq!(denied, GqlOutcome::Denied);
        let missing = classify_graphql(r#"{"data":{"submission":null}}"#, "submission");
        assert_eq!(missing, GqlOutcome::NotFound);
    }

    #[test]
    fn adapter_maps_graphql_to_status() {
        let served = graphql_exchange("POST", "https://h/graphql", "a", &raw(r#"{"data":{"submission":{"id":"1"}}}"#), "submission");
        assert_eq!(served.status, 200);
        let denied = graphql_exchange("POST", "https://h/graphql", "a", &raw(r#"{"errors":[{"message":"unauthorized"}]}"#), "submission");
        assert_eq!(denied.status, 403);
        let nf = graphql_exchange("POST", "https://h/graphql", "a", &raw(r#"{"data":{"submission":null}}"#), "submission");
        assert_eq!(nf.status, 404);
    }

    #[test]
    fn needs_two_owners() {
        let one = Creds { roles: vec![Identity { name: "a".into(), known_id: "1".into(), ..Default::default() }], ..Default::default() };
        assert!(!bola_ready(&one));
        assert!(bola_ready(&two_tenants()));
    }

    // A server that serves any identity the owner's object -> IDOR confirmed.
    #[tokio::test]
    async fn broken_server_confirms_cross_identity_read() {
        let obj = r#"{"data":{"submission":{"id":"1","title":"Quarterly Secret Report","note":"Confidential Alpha Figures"}}}"#;
        let send = move |_m: String, _u: String, _h: Vec<(String, String)>, _b: String| {
            std::future::ready(raw(obj))
        };
        let found = run_pass(SCHEMA, "https://nexus.sab.local/graphql", &two_tenants(), &open_scope(), 100, send).await;
        assert!(!found.is_empty(), "a server that serves every identity the object is a BOLA finding");
        assert!(found.iter().all(|f| f.cwe == "639"));
    }

    // A server that serves the object only to its owner -> no finding.
    #[tokio::test]
    async fn enforcing_server_yields_no_finding() {
        let send = move |_m: String, _u: String, h: Vec<(String, String)>, b: String| {
            let auth = h.iter().find(|(k, _)| k.eq_ignore_ascii_case("authorization")).map(|(_, v)| v.clone()).unwrap_or_default();
            // BBB owns object id 1, AAA owns id 2.
            let my_id = if auth.contains("BBB") { "1" } else if auth.contains("AAA") { "2" } else { "" };
            let serves = !my_id.is_empty() && b.contains(&format!("\"{}\"", my_id));
            let body = if serves {
                format!(r#"{{"data":{{"submission":{{"id":"{my_id}","title":"Owned Report","note":"Private To Owner"}}}}}}"#)
            } else {
                r#"{"errors":[{"message":"Not authorized to view this submission","extensions":{"code":"FORBIDDEN"}}],"data":{"submission":null}}"#.to_string()
            };
            std::future::ready(raw(&body))
        };
        let found = run_pass(SCHEMA, "https://nexus.sab.local/graphql", &two_tenants(), &open_scope(), 100, send).await;
        assert!(found.is_empty(), "an enforcing server must produce no BOLA finding, got {}", found.len());
    }
}
