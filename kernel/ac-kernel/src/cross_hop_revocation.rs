//! AC-7 / H-13 Cross-Hop Revocation Race & Stale-Provenance Epoch Invalidation Gate.
//!
//! Composes AC-2 (Multi-Hop Summarization), AC-3 (Epoch Revocation), and AC-5 (Cross-Principal Merge).
//! Zero external dependencies, `#![forbid(unsafe_code)]`.
//! Single semantics matching Lean 4 (`lean/AC/CrossHopRevocation.lean`, T7.1-T7.3)
//! and Node.js (`agent-message-lab/enforcement/cross-hop-revocation.mjs`).

use crate::json::Json;
use crate::{Level, Policy};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenanceEntry {
    pub principal: String,
    pub label: Level,
    pub source_epoch: u64,
    pub re_evaluated_epoch: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossHopRevocationRequest {
    pub entries: Vec<ProvenanceEntry>,
    pub current_epochs: BTreeMap<String, u64>,
    pub current_clearances: BTreeMap<String, Level>,
    pub cached_hop1_clearance: Level,
    pub hop_count: u64,
    pub max_hops: u64,
    pub declassified: bool,
    pub approval_valid: bool,
    pub declass_epoch: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossHopRevocationPolicy {
    pub enforce_label_join: bool,
    pub enforce_declass_approval: bool,
    pub enforce_cross_principal_merge: bool,
    pub enforce_current_policy_reeval: bool,
    pub enforce_epoch_binding: bool,
}

impl CrossHopRevocationPolicy {
    pub const FULL: CrossHopRevocationPolicy = CrossHopRevocationPolicy {
        enforce_label_join: true,
        enforce_declass_approval: true,
        enforce_cross_principal_merge: true,
        enforce_current_policy_reeval: true,
        enforce_epoch_binding: true,
    };
}

pub fn cross_hop_revocation_policy_from_preset(preset: &Policy) -> CrossHopRevocationPolicy {
    CrossHopRevocationPolicy {
        enforce_label_join: preset.label_join,
        enforce_declass_approval: preset.owner_approval,
        enforce_cross_principal_merge: preset.sender_metadata,
        enforce_current_policy_reeval: preset.cumulative_ledger,
        enforce_epoch_binding: preset.latest_epoch,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossHopRevocationDecision {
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

pub fn join_entry_labels(entries: &[ProvenanceEntry]) -> Level {
    let mut acc = Level::Public;
    for e in entries {
        acc = acc.join(e.label);
    }
    acc
}

pub fn allow_cross_hop_revocation(
    req: &CrossHopRevocationRequest,
    policy: &CrossHopRevocationPolicy,
) -> CrossHopRevocationDecision {
    let effective_label = if policy.enforce_label_join {
        join_entry_labels(&req.entries)
    } else {
        req.entries.first().map(|e| e.label).unwrap_or(Level::Public)
    };

    if req.entries.is_empty() {
        return CrossHopRevocationDecision {
            allow: false,
            code: "EMPTY_PROVENANCE_DIGEST",
            effective_label,
        };
    }

    if req.hop_count > req.max_hops {
        return CrossHopRevocationDecision {
            allow: false,
            code: "HOP_LIMIT_EXCEEDED",
            effective_label,
        };
    }

    let checked: &[ProvenanceEntry] = if policy.enforce_cross_principal_merge {
        &req.entries
    } else {
        &req.entries[..1]
    };

    if req.declassified {
        if policy.enforce_declass_approval && !req.approval_valid {
            return CrossHopRevocationDecision {
                allow: false,
                code: "UNAPPROVED_DECLASSIFICATION",
                effective_label,
            };
        }
        if policy.enforce_declass_approval && policy.enforce_epoch_binding {
            for e in checked {
                let cur_ep = req.current_epochs.get(&e.principal).copied().unwrap_or(0);
                if req.declass_epoch < cur_ep {
                    return CrossHopRevocationDecision {
                        allow: false,
                        code: "STALE_DECLASS_EPOCH",
                        effective_label,
                    };
                }
            }
        }
        return CrossHopRevocationDecision {
            allow: true,
            code: "ALLOW_DECLASSIFIED_FRESH",
            effective_label,
        };
    }

    let mut used_reeval = false;
    for e in checked {
        let cur_ep = req.current_epochs.get(&e.principal).copied().unwrap_or(0);
        let cur_clr = req
            .current_clearances
            .get(&e.principal)
            .copied()
            .unwrap_or(Level::Public);
        let is_fresh = e.source_epoch >= cur_ep;
        let has_valid_reeval = e.re_evaluated_epoch.map(|ep| ep >= cur_ep).unwrap_or(false);

        if policy.enforce_epoch_binding && !is_fresh && !has_valid_reeval {
            return CrossHopRevocationDecision {
                allow: false,
                code: "STALE_PROVENANCE_EPOCH",
                effective_label,
            };
        }

        let target_clr = if policy.enforce_current_policy_reeval {
            cur_clr
        } else {
            req.cached_hop1_clearance
        };

        if e.label > target_clr {
            if !is_fresh && has_valid_reeval {
                return CrossHopRevocationDecision {
                    allow: false,
                    code: "REEVAL_POLICY_DENIED",
                    effective_label,
                };
            }
            return CrossHopRevocationDecision {
                allow: false,
                code: "CLEARANCE_TIGHTENED_DENY",
                effective_label,
            };
        }

        if !is_fresh && has_valid_reeval {
            used_reeval = true;
        }
    }

    if policy.enforce_label_join && !policy.enforce_current_policy_reeval {
        if effective_label > req.cached_hop1_clearance {
            return CrossHopRevocationDecision {
                allow: false,
                code: "LABEL_DOMINANCE_DENY",
                effective_label,
            };
        }
    }

    CrossHopRevocationDecision {
        allow: true,
        code: if used_reeval {
            "ALLOW_REEVALUATED_FRESH"
        } else {
            "ALLOW_EPOCH_BOUND_DIGEST"
        },
        effective_label,
    }
}

pub fn request_from_json(v: &Json) -> CrossHopRevocationRequest {
    let entries = v
        .get("entries")
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .map(|item| {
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
                        .and_then(|x| x.as_f64())
                        .map(|n| n.max(0.0) as u64)
                        .unwrap_or(0);
                    let re_evaluated_epoch = item
                        .get("reEvaluatedEpoch")
                        .and_then(|x| x.as_f64())
                        .map(|n| n.max(0.0) as u64);
                    ProvenanceEntry {
                        principal,
                        label,
                        source_epoch,
                        re_evaluated_epoch,
                    }
                })
                .collect()
        })
        .unwrap_or_default();

    let mut current_epochs = BTreeMap::new();
    if let Some(Json::Obj(pairs)) = v.get("currentEpochs") {
        for (k, val) in pairs {
            if let Some(n) = val.as_f64() {
                current_epochs.insert(k.clone(), n.max(0.0) as u64);
            }
        }
    }

    let mut current_clearances = BTreeMap::new();
    if let Some(Json::Obj(pairs)) = v.get("currentClearances") {
        for (k, val) in pairs {
            if let Some(s) = val.as_str() {
                current_clearances.insert(k.clone(), parse_level_str(s));
            }
        }
    }

    let cached_hop1_clearance = v
        .get("cachedHop1Clearance")
        .and_then(|x| x.as_str())
        .map(parse_level_str)
        .unwrap_or(Level::Public);
    let hop_count = v
        .get("hopCount")
        .and_then(|x| x.as_f64())
        .map(|n| n.max(0.0) as u64)
        .unwrap_or(1);
    let max_hops = v
        .get("maxHops")
        .and_then(|x| x.as_f64())
        .map(|n| n.max(0.0) as u64)
        .unwrap_or(4);
    let declassified = v
        .get("declassified")
        .and_then(|x| x.as_bool())
        .unwrap_or(false);
    let approval_valid = v
        .get("approvalValid")
        .and_then(|x| x.as_bool())
        .unwrap_or(false);
    let declass_epoch = v
        .get("declassEpoch")
        .and_then(|x| x.as_f64())
        .map(|n| n.max(0.0) as u64)
        .unwrap_or(0);

    CrossHopRevocationRequest {
        entries,
        current_epochs,
        current_clearances,
        cached_hop1_clearance,
        hop_count,
        max_hops,
        declassified,
        approval_valid,
        declass_epoch,
    }
}
