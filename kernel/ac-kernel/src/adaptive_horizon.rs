//! AC-16 / H-46 Adaptive Weak-Subjectivity Horizon Calibration under
//! Heterogeneous Signer-Churn & Variable Unbonding Windows (T16.1-T16.3, AML-016).
//!
//! Single-semantics Rust implementation matching Lean 4 (lean/AC/AdaptiveHorizon.lean)
//! and Node (agent-message-lab/enforcement/adaptive-horizon.mjs).
//! Strictly memory-safe (#![forbid(unsafe_code)]) with 0 external dependencies.

use crate::equivocation_quorum_clock::{
    allow_equivocation_quorum_clock, equivocation_quorum_clock_policy_from_preset,
};
use crate::json::Json;
use crate::weak_subjectivity::{
    allow_weak_subjectivity, request_from_json as ws_request_from_json,
    weak_subjectivity_policy_from_preset, WeakSubjectivityRequest,
};
use crate::{Level, Policy};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdaptiveLinkMeta {
    pub from_epoch: u64,
    pub unbonding_horizon: u64,
    pub link_churn: u64,
}

#[derive(Clone, Debug)]
pub struct AdaptiveHorizonRequest {
    pub ws: WeakSubjectivityRequest,
    pub min_unbonding_floor: u64,
    pub max_link_churn: u64,
    pub max_total_churn: u64,
    pub adaptive_chain_a: Vec<AdaptiveLinkMeta>,
    pub adaptive_chain_b: Vec<AdaptiveLinkMeta>,
}

#[derive(Clone, Copy, Debug)]
pub struct AdaptiveHorizonPolicy {
    pub enforce_label_join: bool,
    pub enforce_chain_authorization: bool,
    pub enforce_joint_consistency: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdaptiveHorizonDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn link_deadline(link: &AdaptiveLinkMeta) -> u64 {
    link.from_epoch.saturating_add(link.unbonding_horizon)
}

pub fn effective_deadline(chain: &[AdaptiveLinkMeta], base_deadline: u64) -> u64 {
    chain
        .iter()
        .map(link_deadline)
        .fold(base_deadline, |acc, d| acc.min(d))
}

pub fn total_chain_churn(chain: &[AdaptiveLinkMeta]) -> u64 {
    chain
        .iter()
        .fold(0u64, |acc, l| acc.saturating_add(l.link_churn))
}

pub fn adaptive_horizon_policy_from_preset(p: &Policy) -> AdaptiveHorizonPolicy {
    AdaptiveHorizonPolicy {
        enforce_label_join: p.label_join,
        enforce_chain_authorization: p.owner_approval,
        enforce_joint_consistency: p.sender_metadata,
        enforce_dispersion_lease: p.cumulative_ledger,
        enforce_seq_epoch_freshness: p.latest_epoch,
    }
}

pub fn allow_adaptive_horizon(
    req: &AdaptiveHorizonRequest,
    policy: &AdaptiveHorizonPolicy,
) -> AdaptiveHorizonDecision {
    let base_preset = Policy {
        label_join: policy.enforce_label_join,
        owner_approval: policy.enforce_chain_authorization,
        sender_metadata: policy.enforce_joint_consistency,
        cumulative_ledger: policy.enforce_dispersion_lease,
        latest_epoch: policy.enforce_seq_epoch_freshness,
        gate_enabled: true,
        id: "AC16",
    };
    let inner_policy = equivocation_quorum_clock_policy_from_preset(&base_preset);
    let ws_policy = weak_subjectivity_policy_from_preset(&base_preset);

    let probe = allow_equivocation_quorum_clock(&req.ws.inner, &inner_policy);
    let effective_label = probe.effective_label;
    let deny = |code: &'static str| AdaptiveHorizonDecision {
        allow: false,
        code,
        effective_label,
    };

    if req.ws.inner.entries.is_empty() {
        return deny("EMPTY_PROVENANCE_DIGEST");
    }
    if req.ws.inner.relay_hop_count > req.ws.inner.max_relay_hops {
        return deny("RELAY_HOP_LIMIT_EXCEEDED");
    }

    if policy.enforce_dispersion_lease {
        if req.min_unbonding_floor == 0 {
            return deny("UNBONDING_FLOOR_VIOLATED");
        }
        for chain in [&req.adaptive_chain_a, &req.adaptive_chain_b] {
            for link in chain {
                if link.unbonding_horizon < req.min_unbonding_floor {
                    return deny("UNBONDING_FLOOR_VIOLATED");
                }
            }
            for link in chain {
                if link.link_churn > req.max_link_churn {
                    return deny("LINK_CHURN_LIMIT_EXCEEDED");
                }
            }
            if total_chain_churn(chain) > req.max_total_churn {
                return deny("CUMULATIVE_CHURN_BUDGET_EXCEEDED");
            }
        }
    }

    if policy.enforce_seq_epoch_freshness {
        for chain in [&req.adaptive_chain_a, &req.adaptive_chain_b] {
            for link in chain {
                if req.ws.target_epoch > link_deadline(link) {
                    return deny("ADAPTIVE_HORIZON_EXCEEDED");
                }
            }
            for link in chain {
                if req.ws.current_epoch > link_deadline(link) {
                    return deny("CHAIN_DEADLINE_EXPIRED");
                }
            }
        }
    }

    if policy.enforce_joint_consistency {
        if req.adaptive_chain_a.len() != req.adaptive_chain_b.len() {
            return deny("CROSS_VERIFIER_ADAPTIVE_CHAIN_DIVERGENCE");
        }
        for (a, b) in req
            .adaptive_chain_a
            .iter()
            .zip(req.adaptive_chain_b.iter())
        {
            if a.unbonding_horizon != b.unbonding_horizon || a.link_churn != b.link_churn {
                return deny("CROSS_VERIFIER_ADAPTIVE_CHAIN_DIVERGENCE");
            }
        }
    }

    let ws_res = allow_weak_subjectivity(&req.ws, &ws_policy);
    if ws_res.allow {
        AdaptiveHorizonDecision {
            allow: true,
            code: "ALLOW_ADAPTIVE_HORIZON_CHAINED_DIGEST",
            effective_label: ws_res.effective_label,
        }
    } else {
        AdaptiveHorizonDecision {
            allow: false,
            code: ws_res.code,
            effective_label: ws_res.effective_label,
        }
    }
}

fn json_u64(v: Option<&Json>, default: u64) -> u64 {
    v.and_then(|x| x.as_f64())
        .map(|n| if n.is_finite() && n >= 0.0 { n as u64 } else { 0 })
        .unwrap_or(default)
}

fn parse_adaptive_chain(v: Option<&Json>) -> Vec<AdaptiveLinkMeta> {
    v.and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .map(|l| AdaptiveLinkMeta {
                    from_epoch: json_u64(l.get("fromEpoch"), 0),
                    unbonding_horizon: json_u64(l.get("unbondingHorizon"), 0),
                    link_churn: json_u64(l.get("linkChurn"), 0),
                })
                .collect()
        })
        .unwrap_or_default()
}

pub fn request_from_json(v: &Json) -> AdaptiveHorizonRequest {
    let ws = ws_request_from_json(v);
    let adaptive_chain_a = parse_adaptive_chain(v.get("chainA"));
    let adaptive_chain_b = if v.get("chainB").is_some() {
        parse_adaptive_chain(v.get("chainB"))
    } else {
        adaptive_chain_a.clone()
    };
    AdaptiveHorizonRequest {
        ws,
        min_unbonding_floor: json_u64(v.get("minUnbondingFloor"), 0),
        max_link_churn: json_u64(v.get("maxLinkChurn"), 0),
        max_total_churn: json_u64(v.get("maxTotalChurn"), 0),
        adaptive_chain_a,
        adaptive_chain_b,
    }
}
