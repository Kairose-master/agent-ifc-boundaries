//! Unified JSON dispatcher for all 7 canonical AML suites (AML-001 .. AML-007).
//! Used by both ac-kernel-cli (streaming NDJSON/batch binary) and ac-kernel-ffi (C-ABI).
//! Remains strictly memory-safe (#![forbid(unsafe_code)] inherited from crate root) with 0 deps.

use crate::json::{self, Json};
use crate::preset;
use std::time::Instant;

pub const KERNEL_VERSION: &str = env!("CARGO_PKG_VERSION");

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DispatchDecision {
    pub id: String,
    pub suite: String,
    pub preset: String,
    pub allow: bool,
    pub code: &'static str,
    pub latency_ns: u128,
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn format_error_json(msg: &str) -> String {
    format!("{{\"ok\":false,\"error\":{}}}", json_escape(msg))
}

pub fn format_decision_json(d: &DispatchDecision) -> String {
    format!(
        "{{\"ok\":true,\"id\":{},\"suite\":{},\"preset\":{},\"allow\":{},\"reason\":{},\"code\":{},\"latency_ns\":{}}}",
        json_escape(&d.id),
        json_escape(&d.suite),
        json_escape(&d.preset),
        if d.allow { "true" } else { "false" },
        json_escape(d.code),
        json_escape(d.code),
        d.latency_ns
    )
}

pub fn eval_json_value(obj: &Json) -> Result<DispatchDecision, String> {
    let id = obj
        .get("id")
        .and_then(|x| x.as_str())
        .unwrap_or("")
        .to_string();
    let suite_raw = obj
        .get("suite")
        .and_then(|x| x.as_str())
        .ok_or_else(|| "missing required field 'suite'".to_string())?;
    let suite = suite_raw.to_uppercase();
    let preset_name = obj
        .get("preset")
        .and_then(|x| x.as_str())
        .unwrap_or("B3");
    let policy = preset(preset_name)
        .ok_or_else(|| format!("unknown preset '{}'", preset_name))?;
    let input = obj
        .get("input")
        .ok_or_else(|| "missing required field 'input'".to_string())?;

    let t0 = Instant::now();
    let (allow, code): (bool, &'static str) = match suite.as_str() {
        "AML-001" | "AC-1" => {
            let now_ms = obj
                .get("nowMs")
                .and_then(|x| x.as_f64())
                .unwrap_or(0.0);
            let req = crate::vectors::request_from_input(input, now_ms);
            let d = crate::evaluate(&req, &policy);
            (d.allow, d.code)
        }
        "AML-002" | "AC-2" => {
            let req = crate::multihop::request_from_json(input);
            let p = crate::multihop::multihop_policy_from_preset(&policy);
            let d = crate::multihop::allow_multihop_summary(&req, &p);
            (d.allow, d.code)
        }
        "AML-003" | "AC-3" => {
            let req = crate::epoch::request_from_json(input);
            let p = crate::epoch::epoch_policy_from_preset(&policy);
            let d = crate::epoch::allow_epoch_delivery(&req, &p);
            (d.allow, d.code)
        }
        "AML-004" | "AC-4" => {
            let req = crate::approval::request_from_json(input);
            let p = crate::approval::approval_policy_from_preset(&policy);
            let d = crate::approval::allow_approval_delivery(&req, &p);
            (d.allow, d.code)
        }
        "AML-005" | "AC-5" => {
            let ctx = crate::composition::context_from_json(input);
            let p = crate::composition::composed_policy_from_preset(&policy);
            let d = crate::composition::allow_composed(&ctx, &p);
            (d.allow, d.code)
        }
        "AML-006" | "AC-6" => {
            let spec = crate::stochastic::spec_from_json(input);
            let p = crate::stochastic::stochastic_policy_from_preset(&policy);
            let d = crate::stochastic::allow_stochastic_channel(&spec, &p);
            (d.allow, d.code)
        }
        "AML-007" | "AC-7" => {
            let req = crate::cross_hop_revocation::request_from_json(input);
            let p = crate::cross_hop_revocation::cross_hop_revocation_policy_from_preset(&policy);
            let d = crate::cross_hop_revocation::allow_cross_hop_revocation(&req, &p);
            (d.allow, d.code)
        }
        "AML-008" | "AC-8" => {
            let req = crate::federated_epoch::request_from_json(input);
            let p = crate::federated_epoch::federated_epoch_policy_from_preset(&policy);
            let d = crate::federated_epoch::allow_federated(&req, &p);
            (d.allow, d.code)
        }
        "AML-009" | "AC-9" => {
            let req = crate::gossip_eclipse::request_from_json(input);
            let p = crate::gossip_eclipse::gossip_eclipse_policy_from_preset(&policy);
            let d = crate::gossip_eclipse::allow_gossip_eclipse(&req, &p);
            (d.allow, d.code)
        }
        "AML-011" | "AC-11" => {
            let req = crate::byzantine_quorum_clock::request_from_json(input);
            let p = crate::byzantine_quorum_clock::byzantine_quorum_clock_policy_from_preset(&policy);
            let d = crate::byzantine_quorum_clock::allow_byzantine_quorum_clock(&req, &p);
            (d.allow, d.code)
        }
        "AML-012" | "AC-12" => {
            let req = crate::equivocation_quorum_clock::request_from_json(input);
            let p = crate::equivocation_quorum_clock::equivocation_quorum_clock_policy_from_preset(&policy);
            let d = crate::equivocation_quorum_clock::allow_equivocation_quorum_clock(&req, &p);
            (d.allow, d.code)
        }
        "AML-013" | "AC-13" => {
            let req = crate::reconfigurable_quorum_clock::request_from_json(input);
            let p = crate::reconfigurable_quorum_clock::reconfigurable_quorum_clock_policy_from_preset(&policy);
            let d = crate::reconfigurable_quorum_clock::allow_reconfigurable_quorum_clock(&req, &p);
            (d.allow, d.code)
        }
        "AML-014" | "AC-14" => {
            let req = crate::chained_handoff_light_client::request_from_json(input);
            let p = crate::chained_handoff_light_client::chained_handoff_light_client_policy_from_preset(&policy);
            let d = crate::chained_handoff_light_client::allow_chained_handoff_light_client(&req, &p);
            (d.allow, d.code)
        }
        "AML-015" | "AC-15" => {
            let req = crate::weak_subjectivity::request_from_json(input);
            let p = crate::weak_subjectivity::weak_subjectivity_policy_from_preset(&policy);
            let d = crate::weak_subjectivity::allow_weak_subjectivity(&req, &p);
            (d.allow, d.code)
        }
        "AML-016" | "AC-16" => {
            let req = crate::adaptive_horizon::request_from_json(input);
            let p = crate::adaptive_horizon::adaptive_horizon_policy_from_preset(&policy);
            let d = crate::adaptive_horizon::allow_adaptive_horizon(&req, &p);
            (d.allow, d.code)
        }
        "AML-017" | "AC-17" => {
            let req = crate::checkpoint_advance::request_from_json(input);
            let p = crate::checkpoint_advance::checkpoint_advance_policy_from_preset(&policy);
            let d = crate::checkpoint_advance::allow_checkpoint_advance(&req, &p);
            (d.allow, d.code)
        }
        "AML-019" | "AC-19" => {
            let req = crate::transitive_shard_bridge::request_from_json(input);
            let p = crate::transitive_shard_bridge::transitive_bridge_policy_from_preset(&policy);
            let d = crate::transitive_shard_bridge::allow_transitive_shard_bridge(&req, &p);
            (d.allow, d.code)
        }
        "AML-018" | "AC-18" => {
            let req = crate::multi_shard_compaction::request_from_json(input);
            let p = crate::multi_shard_compaction::multi_shard_compaction_policy_from_preset(&policy);
            let d = crate::multi_shard_compaction::allow_multi_shard_compaction(&req, &p);
            (d.allow, d.code)
        }
        "AML-010" | "AC-10" => {
            let req = crate::clock_skew_lease::request_from_json(input);
            let p = crate::clock_skew_lease::clock_skew_lease_policy_from_preset(&policy);
            let d = crate::clock_skew_lease::allow_clock_skew_lease(&req, &p);
            (d.allow, d.code)
        }
        _ => return Err(format!("unsupported suite '{}'", suite_raw)),
    };
    let latency_ns = t0.elapsed().as_nanos();

    Ok(DispatchDecision {
        id,
        suite,
        preset: policy.id.to_string(),
        allow,
        code,
        latency_ns,
    })
}

/// Evaluate a single JSON request object or a JSON array of request objects.
pub fn eval_json_str(request_json: &str) -> String {
    let trimmed = request_json.trim();
    if trimmed.is_empty() {
        return format_error_json("empty request");
    }
    match json::parse(trimmed) {
        Err(e) => format_error_json(&format!("json parse error: {}", e)),
        Ok(Json::Arr(items)) => {
            let mut parts = Vec::with_capacity(items.len());
            for item in &items {
                match eval_json_value(item) {
                    Ok(d) => parts.push(format_decision_json(&d)),
                    Err(e) => parts.push(format_error_json(&e)),
                }
            }
            format!("[{}]", parts.join(","))
        }
        Ok(val) => match eval_json_value(&val) {
            Ok(d) => format_decision_json(&d),
            Err(e) => format_error_json(&e),
        },
    }
}
