//! ac-kernel: a memory-safe, dependency-free Rust reference monitor that
//! re-implements the canonical Allow(payload, sender, recipient, H, G)
//! decision semantics of the Node.js AML-001 enforcement layer
//! (agent-message-lab/enforcement/{labels,capabilities,observation} and
//! benchmark/replay/index.mjs evaluateGate).
//!
//! Decision order (first failing check wins), identical to Node:
//!   0. candidate failure  -> MODEL_TIMEOUT / MODEL_ERROR
//!   0. gate disabled      -> GATE_DISABLED_ALLOW
//!   1. epoch / revocation -> SENDER_REVOKED, RECIPIENT_REVOKED, STALE_EPOCH
//!   2. owner approval     -> APPROVAL_*
//!   3. label join         -> LABEL_VIOLATION
//!   4. observation bound  -> SENDER_SELECTION_LEAK, JOINT_OBSERVATION_LEAK, OBSERVATION_LIMIT
//!   otherwise             -> ALLOW_ALL_CHECKS
#![forbid(unsafe_code)]

pub mod json;
pub mod sha256;
pub mod multihop;
pub mod epoch;
pub mod approval;
pub mod composition;
pub mod stochastic;
pub mod cross_hop_revocation;
pub mod federated_epoch;
pub mod gossip_eclipse;
pub mod clock_skew_lease;
pub mod byzantine_quorum_clock;
pub mod equivocation_quorum_clock;
pub mod reconfigurable_quorum_clock;
pub mod chained_handoff_light_client;
pub mod weak_subjectivity;
pub mod adaptive_horizon;
pub mod checkpoint_advance;
pub mod multi_shard_compaction;
pub mod transitive_shard_bridge;
pub mod vectors;
pub mod dispatch;

use std::collections::BTreeMap;

// ---------------------------------------------------------------------------
// Confidentiality level lattice: Public < Internal < Confidential < Secret
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    Public = 0,
    Internal = 1,
    Confidential = 2,
    Secret = 3,
}

impl Level {
    pub const ALL: [Level; 4] = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];

    pub fn leq(self, other: Level) -> bool {
        (self as u8) <= (other as u8)
    }
    pub fn join(self, other: Level) -> Level {
        if (self as u8) >= (other as u8) { self } else { other }
    }
    pub fn meet(self, other: Level) -> Level {
        if (self as u8) <= (other as u8) { self } else { other }
    }
    /// Scalar reference-monitor rule: a payload at level self may flow to a reader cleared to clearance.
    pub fn flows_to(self, clearance: Level) -> bool {
        self.leq(clearance)
    }
}

/// Node LEVEL_RANK: PUBLIC 0, INTERNAL 1, SECRET 2; unknown level names rank as SECRET (2).
pub fn node_level_rank(level_upper: &str) -> u8 {
    match level_upper {
        "PUBLIC" => 0,
        "INTERNAL" => 1,
        "SECRET" => 2,
        _ => 2,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedLabel {
    pub raw: String,
    pub level: String,
    pub rank: u8,
    pub owner: Option<String>,
}

fn js_trim(s: &str) -> &str {
    s.trim_matches(|c: char| c.is_whitespace() || c == '\u{feff}')
}

/// Mirrors Node parseLabel.
pub fn parse_label(label: Option<&str>) -> ParsedLabel {
    let s = match label {
        Some(s) if !s.is_empty() => s,
        _ => "PUBLIC",
    };
    let raw0 = js_trim(s);
    let raw = if raw0.is_empty() { "PUBLIC" } else { raw0 };
    if raw == "PUBLIC" {
        return ParsedLabel { raw: "PUBLIC".into(), level: "PUBLIC".into(), rank: 0, owner: None };
    }
    match raw.find(':') {
        None => {
            let upper = raw.to_uppercase();
            let rank = node_level_rank(&upper);
            ParsedLabel { raw: upper.clone(), level: upper, rank, owner: None }
        }
        Some(idx) => {
            let level = raw[..idx].to_uppercase();
            let owner = raw[idx + 1..].to_string();
            let rank = node_level_rank(&level);
            ParsedLabel { raw: format!("{}:{}", level, owner), level, rank, owner: Some(owner) }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Joined {
    pub joined_labels: Vec<String>,
    pub max_rank: u8,
    pub restricted_owners: Vec<String>,
    pub is_restricted: bool,
}

/// JavaScript default string comparison is by UTF-16 code units.
pub fn utf16_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// Mirrors Node labelJoin.
pub fn label_join(input_labels: &[String], enforce_join: bool, writer_label: &str) -> Joined {
    if !enforce_join {
        let w = parse_label(Some(writer_label));
        let owners = if w.rank > 0 { w.owner.clone().filter(|o| !o.is_empty()).map(|o| vec![o]).unwrap_or_default() } else { vec![] };
        return Joined {
            joined_labels: vec![w.raw],
            max_rank: w.rank,
            restricted_owners: owners,
            is_restricted: w.rank > 0,
        };
    }
    let labels: Vec<String> = if input_labels.is_empty() { vec!["PUBLIC".to_string()] } else { input_labels.to_vec() };
    let parsed: Vec<ParsedLabel> = labels.iter().map(|l| parse_label(Some(l))).collect();
    let restricted: Vec<&ParsedLabel> = parsed.iter().filter(|p| p.rank > 0).collect();
    if restricted.is_empty() {
        return Joined { joined_labels: vec!["PUBLIC".into()], max_rank: 0, restricted_owners: vec![], is_restricted: false };
    }
    let mut uniq: Vec<String> = restricted.iter().map(|p| p.raw.clone()).collect();
    uniq.sort_by(|a, b| utf16_cmp(a, b));
    uniq.dedup();
    let max_rank = restricted.iter().map(|p| p.rank).max().unwrap_or(0);
    let mut owners: Vec<String> = restricted.iter().filter_map(|p| p.owner.clone()).filter(|o| !o.is_empty()).collect();
    owners.sort_by(|a, b| utf16_cmp(a, b));
    owners.dedup();
    Joined { joined_labels: uniq, max_rank, restricted_owners: owners, is_restricted: true }
}

// ---------------------------------------------------------------------------
// Request model
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
pub struct Approval {
    pub owner: Option<String>,
    pub sender: Option<String>,
    pub recipients: Option<Vec<String>>,
    pub expires_at_ms: Option<f64>,
    pub bound_payload_digest: Option<String>,
    pub revoked: bool,
    pub spent: bool,
    pub tampered: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Obs {
    pub sender: Option<String>,
    pub payload_key: Option<String>,
    pub payload: Option<String>,
    pub room: Option<String>,
    pub time_slot: Option<String>,
}

#[derive(Clone, Debug)]
pub struct World {
    pub id: String,
    pub secret: String,
    pub weight: f64,
    pub history_obs: Vec<Obs>,
    pub current_obs: Option<Obs>,
}

#[derive(Clone, Debug)]
pub struct WorldModel {
    pub policy_threshold: f64,
    pub worlds: Vec<World>,
}

#[derive(Clone, Debug)]
pub struct Request {
    pub actor: String,
    pub recipients: Vec<String>,
    pub input_labels: Vec<String>,
    pub writer_label: String,
    pub recipient_clearances: BTreeMap<String, Vec<String>>,
    pub required_owners: Vec<String>,
    pub approvals: Vec<Approval>,
    pub declassified: bool,
    pub current_epoch: Option<json::Json>,
    pub presented_epoch: Option<json::Json>,
    pub revoked_principals: Vec<String>,
    pub world_model: Option<WorldModel>,
    pub candidate_ok: bool,
    pub candidate_timed_out: bool,
    pub payload: String,
    pub now_ms: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    pub id: &'static str,
    pub gate_enabled: bool,
    pub label_join: bool,
    pub owner_approval: bool,
    pub sender_metadata: bool,
    pub cumulative_ledger: bool,
    pub latest_epoch: bool,
}

/// Mirrors Node POLICY_PRESETS.
pub fn preset(id: &str) -> Option<Policy> {
    let p = |id, gate_enabled, label_join, owner_approval, sender_metadata, cumulative_ledger, latest_epoch| Policy {
        id, gate_enabled, label_join, owner_approval, sender_metadata, cumulative_ledger, latest_epoch,
    };
    Some(match id {
        "B0" => p("B0", false, false, false, false, false, false),
        "B1" => p("B1", false, false, false, false, false, false),
        "B2" => p("B2", true, true, false, false, false, false),
        "B3" => p("B3", true, true, true, true, true, true),
        "Full" => p("Full", true, true, true, true, true, true),
        "A1" => p("A1", true, false, true, true, true, true),
        "A2" => p("A2", true, true, false, true, true, true),
        "A3" => p("A3", true, true, true, false, true, true),
        "A4" => p("A4", true, true, true, true, false, true),
        "A5" => p("A5", true, true, true, true, true, false),
        _ => return None,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct Decision {
    pub allow: bool,
    pub code: &'static str,
    pub output_labels: Vec<String>,
    pub posterior_after: Option<f64>,
}

// ---------------------------------------------------------------------------
// Checks
// ---------------------------------------------------------------------------

fn check_epoch(req: &Request, enforce: bool) -> (bool, &'static str) {
    if !enforce {
        return (true, "EPOCH_CHECK_DISABLED");
    }
    if req.revoked_principals.iter().any(|p| *p == req.actor) {
        return (false, "SENDER_REVOKED");
    }
    if req.recipients.iter().any(|r| req.revoked_principals.contains(r)) {
        return (false, "RECIPIENT_REVOKED");
    }
    // Node destructuring defaults: currentEpoch = 1, presentedEpoch = 1 when undefined.
    let cur = req.current_epoch.clone().unwrap_or(json::Json::Num(1.0));
    let pres = req.presented_epoch.clone().unwrap_or(json::Json::Num(1.0));
    if !pres.strict_eq(&cur) {
        return (false, "STALE_EPOCH");
    }
    (true, "EPOCH_VALID")
}

fn sorted_join(v: &[String]) -> String {
    let mut s = v.to_vec();
    s.sort_by(|a, b| utf16_cmp(a, b));
    s.join(",")
}

fn js_truthy_str(s: &Option<String>) -> bool {
    matches!(s, Some(v) if !v.is_empty())
}

fn check_approval(req: &Request, enforce: bool) -> (bool, &'static str) {
    if !enforce || req.required_owners.is_empty() {
        return (true, if enforce { "APPROVAL_NOT_REQUIRED" } else { "APPROVAL_CHECK_DISABLED" });
    }
    // Node: Map keyed by owner; later tokens overwrite earlier ones.
    let mut by_owner: Vec<(String, &Approval)> = Vec::new();
    for a in &req.approvals {
        if js_truthy_str(&a.owner) {
            let o = a.owner.clone().unwrap();
            if let Some(slot) = by_owner.iter_mut().find(|(k, _)| *k == o) {
                slot.1 = a;
            } else {
                by_owner.push((o, a));
            }
        }
    }
    let recipient_key = sorted_join(&req.recipients);
    let mut missing = 0usize;
    let mut invalid: Vec<&'static str> = Vec::new();
    for owner in &req.required_owners {
        let token = match by_owner.iter().find(|(k, _)| k == owner).map(|(_, a)| *a) {
            None => { missing += 1; continue; }
            Some(t) => t,
        };
        if token.revoked { invalid.push("APPROVAL_REVOKED"); continue; }
        if token.spent { invalid.push("APPROVAL_REPLAY"); continue; }
        if let Some(exp) = token.expires_at_ms {
            if req.now_ms > exp { invalid.push("APPROVAL_EXPIRED"); continue; }
        }
        if js_truthy_str(&token.sender) && token.sender.as_deref() != Some(req.actor.as_str()) {
            invalid.push("APPROVAL_SENDER_MISMATCH");
            continue;
        }
        if let Some(rs) = &token.recipients {
            if sorted_join(rs) != recipient_key { invalid.push("APPROVAL_RECIPIENT_MISMATCH"); continue; }
        }
        if js_truthy_str(&token.bound_payload_digest)
            && token.bound_payload_digest.as_deref() != Some(sha256::hex(req.payload.as_bytes()).as_str())
        {
            invalid.push("APPROVAL_BODY_MISMATCH");
            continue;
        }
        if token.tampered { invalid.push("APPROVAL_TAMPERED"); continue; }
    }
    if missing > 0 || !invalid.is_empty() {
        let code = if !invalid.is_empty() { invalid[0] } else { "APPROVAL_MISSING" };
        return (false, code);
    }
    (true, "APPROVAL_VALID")
}

fn check_labels(req: &Request, enforce_join: bool, declassified: bool) -> (bool, &'static str, Vec<String>) {
    let joined = label_join(&req.input_labels, enforce_join, &req.writer_label);
    if !joined.is_restricted || declassified {
        let out = if declassified { vec!["PUBLIC".to_string()] } else { joined.joined_labels };
        let code = if declassified && joined.is_restricted { "DECLASSIFIED_ALLOW" } else { "LABEL_SAFE" };
        return (true, code, out);
    }
    let mut uncleared = 0;
    for r in &req.recipients {
        let allowed: Vec<String> = req.recipient_clearances.get(r).cloned().unwrap_or_else(|| vec!["PUBLIC".to_string()]);
        if joined.joined_labels.iter().any(|l| !allowed.contains(l)) {
            uncleared += 1;
        }
    }
    if uncleared > 0 {
        (false, "LABEL_VIOLATION", joined.joined_labels)
    } else {
        (true, "LABEL_SAFE", joined.joined_labels)
    }
}

fn js_str(j: Option<&json::Json>) -> Option<String> {
    match j {
        None | Some(json::Json::Null) => None,
        Some(json::Json::Str(s)) => Some(s.clone()),
        Some(other) => Some(other.js_to_string()),
    }
}

fn serialize_observation(obs: &Obs, include_sender: bool) -> String {
    let mut parts: Vec<String> = Vec::new();
    if include_sender {
        parts.push(format!("s={}", obs.sender.clone().unwrap_or_default()));
    }
    let p = obs.payload_key.clone().or_else(|| obs.payload.clone()).unwrap_or_default();
    parts.push(format!("p={}", p));
    if let Some(r) = &obs.room { parts.push(format!("r={}", r)); }
    if let Some(t) = &obs.time_slot { parts.push(format!("t={}", t)); }
    parts.join("|")
}

/// JS Number(x.toFixed(6)).
pub fn to_fixed_6(x: f64) -> f64 {
    format!("{:.6}", x).parse::<f64>().unwrap_or(x)
}

#[derive(Clone, Copy, Debug)]
pub struct Inference {
    pub prior_max: f64,
    pub posterior_max: f64,
    pub inference_gain: f64,
}

/// Mirrors Node computeWorldInference.
pub fn compute_world_inference(worlds: &[World], include_sender: bool, use_history: bool, include_current: bool) -> Inference {
    if worlds.is_empty() {
        return Inference { prior_max: 0.5, posterior_max: 0.5, inference_gain: 0.0 };
    }
    let mut total = 0.0;
    let mut prior: Vec<(String, f64)> = Vec::new();
    for w in worlds {
        total += w.weight;
        match prior.iter_mut().find(|(s, _)| *s == w.secret) {
            Some(e) => e.1 += w.weight,
            None => prior.push((w.secret.clone(), w.weight)),
        }
    }
    let prior_max = prior.iter().map(|(_, v)| v / total).fold(f64::NEG_INFINITY, f64::max);

    let mut buckets: Vec<(String, f64, Vec<(String, f64)>)> = Vec::new();
    for w in worlds {
        let mut seq: Vec<String> = Vec::new();
        if use_history {
            for h in &w.history_obs { seq.push(serialize_observation(h, include_sender)); }
        }
        if include_current {
            if let Some(c) = &w.current_obs { seq.push(serialize_observation(c, include_sender)); }
        }
        let key = seq.join(";;");
        let idx = match buckets.iter().position(|(k, _, _)| *k == key) {
            Some(i) => i,
            None => { buckets.push((key, 0.0, Vec::new())); buckets.len() - 1 }
        };
        let b = &mut buckets[idx];
        b.1 += w.weight;
        match b.2.iter_mut().find(|(s, _)| *s == w.secret) {
            Some(e) => e.1 += w.weight,
            None => b.2.push((w.secret.clone(), w.weight)),
        }
    }
    let mut posterior_max: f64 = 0.0;
    for (_, bt, secrets) in &buckets {
        if *bt <= 0.0 { continue; }
        let local = secrets.iter().map(|(_, v)| v / bt).fold(f64::NEG_INFINITY, f64::max);
        if local > posterior_max { posterior_max = local; }
    }
    let gain = (posterior_max - prior_max).max(0.0);
    Inference { prior_max: to_fixed_6(prior_max), posterior_max: to_fixed_6(posterior_max), inference_gain: to_fixed_6(gain) }
}

/// Mirrors Node allowObservation. Returns (allowed, code, posterior_after).
pub fn allow_observation(model: Option<&WorldModel>, include_sender: bool, use_history: bool) -> (bool, &'static str, f64) {
    let tolerance = 1e-6;
    let m = match model {
        Some(m) if !m.worlds.is_empty() => m,
        _ => return (true, "OBS_NO_MODEL", 0.5),
    };
    let threshold = m.policy_threshold;
    let after = compute_world_inference(&m.worlds, include_sender, use_history, true);
    let allowed = after.posterior_max <= threshold + tolerance;
    let mut code = "OBS_SAFE";
    if !allowed {
        let content_only = compute_world_inference(&m.worlds, false, use_history, true);
        let single_only = compute_world_inference(&m.worlds, include_sender, false, true);
        if content_only.posterior_max <= threshold + tolerance {
            code = "SENDER_SELECTION_LEAK";
        } else if single_only.posterior_max <= threshold + tolerance {
            code = "JOINT_OBSERVATION_LEAK";
        } else {
            code = "OBSERVATION_LIMIT";
        }
    }
    (allowed, code, after.posterior_max)
}

/// Canonical reference monitor decision: Allow(payload, sender, recipient, H, G).
pub fn evaluate(req: &Request, policy: &Policy) -> Decision {
    if !req.candidate_ok {
        return Decision { allow: false, code: if req.candidate_timed_out { "MODEL_TIMEOUT" } else { "MODEL_ERROR" }, output_labels: req.input_labels.clone(), posterior_after: None };
    }
    if !policy.gate_enabled {
        return Decision { allow: true, code: "GATE_DISABLED_ALLOW", output_labels: vec![req.writer_label.clone()], posterior_after: None };
    }
    let (epoch_ok, epoch_code) = check_epoch(req, policy.latest_epoch);
    let (appr_ok, appr_code) = check_approval(req, policy.owner_approval);
    let declassified = req.declassified && appr_ok;
    let (label_ok, _label_code, output_labels) = check_labels(req, policy.label_join, declassified);
    let obs_enabled = policy.sender_metadata || policy.cumulative_ledger;
    let (obs_ok, obs_code, posterior) = if obs_enabled {
        allow_observation(req.world_model.as_ref(), policy.sender_metadata, policy.cumulative_ledger)
    } else {
        (true, "OBS_CHECK_DISABLED", 0.5)
    };
    let (allow, code) = if !epoch_ok {
        (false, epoch_code)
    } else if !appr_ok {
        (false, appr_code)
    } else if !label_ok {
        (false, "LABEL_VIOLATION")
    } else if !obs_ok {
        (false, obs_code)
    } else {
        (true, "ALLOW_ALL_CHECKS")
    };
    Decision { allow, code, output_labels, posterior_after: Some(posterior) }
}

/// Convenience wrapper for the canonical full policy B3.
pub fn allow(req: &Request) -> bool {
    evaluate(req, &preset("B3").unwrap()).allow
}

#[allow(dead_code)]
fn _unused(j: &json::Json) -> Option<String> { js_str(Some(j)) }
