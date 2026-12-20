//! AC-8 / H-24 Byzantine / Split-Brain Epoch Table Divergence Across Federated Relays Gate.
//!
//! Composes AC-3 (Epoch Revocation) and AC-5 (Cross-Principal Composition) across partitioned
//! federated multi-hop relays without global synchronous locking.
//! Zero external dependencies, `#![forbid(unsafe_code)]`.
//! Single semantics matching Lean 4 (`lean/AC/FederatedEpoch.lean`, T8.1-T8.3)
//! and Node.js (`agent-message-lab/enforcement/federated-epoch.mjs`).

use crate::json::Json;
use crate::{Level, Policy};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FederatedProvEntry {
    pub principal: String,
    pub label: Level,
    pub source_epoch: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FederatedEpochRequest {
    pub entries: Vec<FederatedProvEntry>,
    pub local_epochs: BTreeMap<String, u64>,
    pub watermark_epochs: BTreeMap<String, u64>,
    pub quorum_floor: BTreeMap<String, u64>,
    pub watermark_sig_valid: bool,
    pub quorum_valid: bool,
    pub effective_clearances: BTreeMap<String, Level>,
    pub cached_local_clearance: Level,
    pub relay_hop_count: u64,
    pub max_relay_hops: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FederatedEpochPolicy {
    pub enforce_label_join: bool,
    pub enforce_watermark_sig: bool,
    pub enforce_cross_principal_merge: bool,
    pub enforce_quorum_floor: bool,
    pub enforce_watermark_gossip: bool,
}

impl FederatedEpochPolicy {
    pub const FULL: FederatedEpochPolicy = FederatedEpochPolicy {
        enforce_label_join: true,
        enforce_watermark_sig: true,
        enforce_cross_principal_merge: true,
        enforce_quorum_floor: true,
        enforce_watermark_gossip: true,
    };
}

pub fn federated_epoch_policy_from_preset(preset: &Policy) -> FederatedEpochPolicy {
    FederatedEpochPolicy {
        enforce_label_join: preset.label_join,
        enforce_watermark_sig: preset.owner_approval,
        enforce_cross_principal_merge: preset.sender_metadata,
        enforce_quorum_floor: preset.cumulative_ledger,
        enforce_watermark_gossip: preset.latest_epoch,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FederatedEpochDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn parse_level_str(s: &str) -> Level {
    match s {
        "PUBLIC" => Level::Public,
        "INTERNAL" => Level::Internal,
        "CONFIDENTIAL" => Level::Confidential,
        "SECRET" => Level::Secret,
        _ => Level::Secret,
    }
}

pub fn join_entry_labels(entries: &[FederatedProvEntry]) -> Level {
    let mut acc = Level::Public;
    for e in entries {
        acc = acc.join(e.label);
    }
    acc
}

/// Pointwise-max causal gossip merge of two epoch vectors (T8.1).
pub fn join_epoch_vectors(
    v1: &BTreeMap<String, u64>,
    v2: &BTreeMap<String, u64>,
) -> BTreeMap<String, u64> {
    let mut out = v1.clone();
    for (k, &val) in v2 {
        out.entry(k.clone())
            .and_modify(|cur| {
                if val > *cur {
                    *cur = val;
                }
            })
            .or_insert(val);
    }
    out
}

/// Effective federated epoch for a principal under `policy`.
pub fn effective_epoch_for(
    req: &FederatedEpochRequest,
    policy: &FederatedEpochPolicy,
    principal: &str,
) -> (u64, u64, u64, u64) {
    let local_ep = req.local_epochs.get(principal).copied().unwrap_or(0);
    let wm_ep = if policy.enforce_watermark_gossip {
        req.watermark_epochs.get(principal).copied().unwrap_or(0)
    } else {
        0
    };
    let q_ep = if policy.enforce_quorum_floor {
        req.quorum_floor.get(principal).copied().unwrap_or(0)
    } else {
        0
    };
    let eff_ep = local_ep.max(wm_ep).max(q_ep);
    (local_ep, wm_ep, q_ep, eff_ep)
}

pub fn allow_federated(
    req: &FederatedEpochRequest,
    policy: &FederatedEpochPolicy,
) -> FederatedEpochDecision {
    let effective_label = if policy.enforce_label_join {
        join_entry_labels(&req.entries)
    } else {
        req.entries.first().map(|e| e.label).unwrap_or(Level::Public)
    };

    if req.entries.is_empty() {
        return FederatedEpochDecision {
            allow: false,
            code: "EMPTY_PROVENANCE_DIGEST",
            effective_label,
        };
    }

    if req.relay_hop_count > req.max_relay_hops {
        return FederatedEpochDecision {
            allow: false,
            code: "RELAY_HOP_LIMIT_EXCEEDED",
            effective_label,
        };
    }

    if policy.enforce_watermark_sig {
        if !req.watermark_sig_valid {
            return FederatedEpochDecision {
                allow: false,
                code: "INVALID_WATERMARK_SIGNATURE",
                effective_label,
            };
        }
        if !req.quorum_valid {
            return FederatedEpochDecision {
                allow: false,
                code: "INVALID_QUORUM_ATTESTATION",
                effective_label,
            };
        }
    }

    let checked: &[FederatedProvEntry] = if policy.enforce_cross_principal_merge {
        &req.entries
    } else {
        &req.entries[..1]
    };

    for e in checked {
        let (local_ep, wm_ep, _q_ep, eff_ep) = effective_epoch_for(req, policy, &e.principal);
        if e.source_epoch < eff_ep {
            let code = if e.source_epoch < local_ep {
                "STALE_LOCAL_EPOCH"
            } else if policy.enforce_watermark_gossip && e.source_epoch < wm_ep {
                "STALE_WATERMARK_EPOCH"
            } else {
                "STALE_QUORUM_FLOOR_EPOCH"
            };
            return FederatedEpochDecision {
                allow: false,
                code,
                effective_label,
            };
        }

        let clearance = if policy.enforce_watermark_gossip || policy.enforce_quorum_floor {
            req.effective_clearances
                .get(&e.principal)
                .copied()
                .unwrap_or(Level::Public)
        } else {
            req.cached_local_clearance
        };

        let check_label = if policy.enforce_label_join {
            e.label
        } else {
            effective_label
        };

        if !check_label.leq(clearance) {
            return FederatedEpochDecision {
                allow: false,
                code: "FEDERATED_CLEARANCE_DENIED",
                effective_label,
            };
        }
    }

    FederatedEpochDecision {
        allow: true,
        code: "ALLOW_FEDERATED_DIGEST",
        effective_label,
    }
}

fn parse_epoch_map(v: Option<&Json>) -> BTreeMap<String, u64> {
    let mut out = BTreeMap::new();
    if let Some(Json::Obj(pairs)) = v {
        for (k, val) in pairs {
            if let Some(n) = val.as_f64().map(|n| if n < 0.0 { 0 } else { n as u64 }) {
                out.insert(k.clone(), n);
            }
        }
    }
    out
}

fn parse_clearance_map(v: Option<&Json>) -> BTreeMap<String, Level> {
    let mut out = BTreeMap::new();
    if let Some(Json::Obj(pairs)) = v {
        for (k, val) in pairs {
            if let Some(s) = val.as_str() {
                out.insert(k.clone(), parse_level_str(s));
            }
        }
    }
    out
}

pub fn request_from_json(v: &Json) -> FederatedEpochRequest {
    let mut entries = Vec::new();
    if let Some(arr) = v.get("entries").and_then(|x| x.as_arr()) {
        for item in arr {
            let principal = item
                .get("principal")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            let label = item
                .get("label")
                .and_then(|x| x.as_str())
                .map(parse_level_str)
                .unwrap_or(Level::Secret);
            let source_epoch = item
                .get("sourceEpoch")
                .and_then(|x| x.as_f64().map(|n| if n < 0.0 { 0 } else { n as u64 }))
                .unwrap_or(0);
            entries.push(FederatedProvEntry {
                principal,
                label,
                source_epoch,
            });
        }
    }

    let local_epochs = parse_epoch_map(v.get("localEpochs"));
    let watermark_epochs = parse_epoch_map(v.get("watermarkEpochs"));
    let quorum_floor = parse_epoch_map(v.get("quorumFloor"));
    let watermark_sig_valid = v
        .get("watermarkSigValid")
        .and_then(|x| x.as_bool())
        .unwrap_or(false);
    let quorum_valid = v
        .get("quorumValid")
        .and_then(|x| x.as_bool())
        .unwrap_or(false);
    let effective_clearances = parse_clearance_map(v.get("effectiveClearances"));
    let cached_local_clearance = v
        .get("cachedLocalClearance")
        .and_then(|x| x.as_str())
        .map(parse_level_str)
        .unwrap_or(Level::Public);
    let relay_hop_count = v
        .get("relayHopCount")
        .and_then(|x| x.as_f64().map(|n| if n < 0.0 { 0 } else { n as u64 }))
        .unwrap_or(1);
    let max_relay_hops = v
        .get("maxRelayHops")
        .and_then(|x| x.as_f64().map(|n| if n < 0.0 { 0 } else { n as u64 }))
        .unwrap_or(6);

    FederatedEpochRequest {
        entries,
        local_epochs,
        watermark_epochs,
        quorum_floor,
        watermark_sig_valid,
        quorum_valid,
        effective_clearances,
        cached_local_clearance,
        relay_hop_count,
        max_relay_hops,
    }
}
