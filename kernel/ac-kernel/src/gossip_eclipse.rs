//! AC-9 / H-26 Adversarial Gossip Eclipse & Stale-Watermark Replay Suppression Gate.
//!
//! Extends AC-8 (H-24) with bounded-freshness watermark leases, anti-entropy quorum
//! heartbeat freshness windows, and per-relay monotonic anti-replay sequence floors.
//! Zero external dependencies, `#![forbid(unsafe_code)]`.
//! Single semantics matching Lean 4 (`lean/AC/GossipEclipse.lean`, T9.1-T9.3)
//! and Node.js (`agent-message-lab/enforcement/gossip-eclipse.mjs`).

use crate::federated_epoch::{join_entry_labels, parse_level_str, FederatedProvEntry};
use crate::json::Json;
use crate::{Level, Policy};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GossipEclipseRequest {
    pub entries: Vec<FederatedProvEntry>,
    pub local_epochs: BTreeMap<String, u64>,
    pub watermark_epochs: BTreeMap<String, u64>,
    pub quorum_floor: BTreeMap<String, u64>,
    pub watermark_sig_valid: bool,
    pub quorum_valid: bool,
    pub now_tick: u64,
    pub wm_issued_at: u64,
    pub wm_lease_ttl: u64,
    pub hb_attested_at: u64,
    pub hb_ttl: u64,
    pub wm_seq: u64,
    pub min_watermark_seq: u64,
    pub hb_seq: u64,
    pub min_heartbeat_seq: u64,
    pub effective_clearances: BTreeMap<String, Level>,
    pub cached_local_clearance: Level,
    pub relay_hop_count: u64,
    pub max_relay_hops: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GossipEclipsePolicy {
    pub enforce_label_join: bool,
    pub enforce_attestation_sig: bool,
    pub enforce_watermark_lease: bool,
    pub enforce_heartbeat_quorum: bool,
    pub enforce_anti_replay_seq: bool,
}

impl GossipEclipsePolicy {
    pub const FULL: GossipEclipsePolicy = GossipEclipsePolicy {
        enforce_label_join: true,
        enforce_attestation_sig: true,
        enforce_watermark_lease: true,
        enforce_heartbeat_quorum: true,
        enforce_anti_replay_seq: true,
    };
}

pub fn gossip_eclipse_policy_from_preset(preset: &Policy) -> GossipEclipsePolicy {
    GossipEclipsePolicy {
        enforce_label_join: preset.label_join,
        enforce_attestation_sig: preset.owner_approval,
        enforce_watermark_lease: preset.sender_metadata,
        enforce_heartbeat_quorum: preset.cumulative_ledger,
        enforce_anti_replay_seq: preset.latest_epoch,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GossipEclipseDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

/// Bounded freshness check matching Lean 4 `leaseFresh` (T9.1).
pub fn lease_fresh(issued_at: u64, ttl: u64, now_tick: u64) -> bool {
    now_tick >= issued_at && now_tick <= issued_at.saturating_add(ttl)
}

/// Advance monotonic anti-replay floors matching Lean 4 `advanceReplayState` (T9.1e/f).
pub fn advance_replay_state(
    min_wm_seq: u64,
    min_hb_seq: u64,
    wm_seq: u64,
    hb_seq: u64,
) -> (u64, u64) {
    (min_wm_seq.max(wm_seq), min_hb_seq.max(hb_seq))
}

pub fn allow_gossip_eclipse(
    req: &GossipEclipseRequest,
    policy: &GossipEclipsePolicy,
) -> GossipEclipseDecision {
    let effective_label = if policy.enforce_label_join {
        join_entry_labels(&req.entries)
    } else {
        req.entries.first().map(|e| e.label).unwrap_or(Level::Public)
    };

    if req.entries.is_empty() {
        return GossipEclipseDecision {
            allow: false,
            code: "EMPTY_PROVENANCE_DIGEST",
            effective_label,
        };
    }

    if req.relay_hop_count > req.max_relay_hops {
        return GossipEclipseDecision {
            allow: false,
            code: "RELAY_HOP_LIMIT_EXCEEDED",
            effective_label,
        };
    }

    if policy.enforce_attestation_sig {
        if !req.watermark_sig_valid {
            return GossipEclipseDecision {
                allow: false,
                code: "INVALID_WATERMARK_SIGNATURE",
                effective_label,
            };
        }
        if !req.quorum_valid {
            return GossipEclipseDecision {
                allow: false,
                code: "INVALID_QUORUM_ATTESTATION",
                effective_label,
            };
        }
    }

    if policy.enforce_watermark_lease {
        if req.now_tick < req.wm_issued_at {
            return GossipEclipseDecision {
                allow: false,
                code: "FUTURE_WATERMARK_LEASE",
                effective_label,
            };
        }
        if req.now_tick > req.wm_issued_at.saturating_add(req.wm_lease_ttl) {
            return GossipEclipseDecision {
                allow: false,
                code: "EXPIRED_WATERMARK_LEASE",
                effective_label,
            };
        }
    }

    if policy.enforce_heartbeat_quorum {
        if req.now_tick < req.hb_attested_at {
            return GossipEclipseDecision {
                allow: false,
                code: "FUTURE_QUORUM_HEARTBEAT",
                effective_label,
            };
        }
        if req.now_tick > req.hb_attested_at.saturating_add(req.hb_ttl) {
            return GossipEclipseDecision {
                allow: false,
                code: "EXPIRED_QUORUM_HEARTBEAT",
                effective_label,
            };
        }
    }

    if policy.enforce_anti_replay_seq {
        if req.wm_seq < req.min_watermark_seq {
            return GossipEclipseDecision {
                allow: false,
                code: "STALE_WATERMARK_SEQ_REPLAY",
                effective_label,
            };
        }
        if req.hb_seq < req.min_heartbeat_seq {
            return GossipEclipseDecision {
                allow: false,
                code: "STALE_HEARTBEAT_SEQ_REPLAY",
                effective_label,
            };
        }
    }

    let checked: &[FederatedProvEntry] = if policy.enforce_watermark_lease {
        &req.entries
    } else {
        &req.entries[..1]
    };

    for e in checked {
        let local_ep = req.local_epochs.get(&e.principal).copied().unwrap_or(0);
        let wm_ep = if policy.enforce_anti_replay_seq {
            req.watermark_epochs.get(&e.principal).copied().unwrap_or(0)
        } else {
            0
        };
        let q_ep = if policy.enforce_heartbeat_quorum {
            req.quorum_floor.get(&e.principal).copied().unwrap_or(0)
        } else {
            0
        };
        let eff_ep = local_ep.max(wm_ep).max(q_ep);

        if e.source_epoch < eff_ep {
            let code = if e.source_epoch < local_ep {
                "STALE_LOCAL_EPOCH"
            } else if policy.enforce_anti_replay_seq && e.source_epoch < wm_ep {
                "STALE_WATERMARK_EPOCH"
            } else {
                "STALE_QUORUM_FLOOR_EPOCH"
            };
            return GossipEclipseDecision {
                allow: false,
                code,
                effective_label,
            };
        }

        let clearance = if policy.enforce_anti_replay_seq || policy.enforce_heartbeat_quorum {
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
            return GossipEclipseDecision {
                allow: false,
                code: "ECLIPSE_CLEARANCE_DENIED",
                effective_label,
            };
        }
    }

    GossipEclipseDecision {
        allow: true,
        code: "ALLOW_ECLIPSE_SAFE_DIGEST",
        effective_label,
    }
}

fn parse_u64_map(v: Option<&Json>) -> BTreeMap<String, u64> {
    let mut out = BTreeMap::new();
    if let Some(Json::Obj(m)) = v {
        for (k, val) in m {
            let ep = val.as_f64().unwrap_or(0.0) as u64;
            out.insert(k.clone(), ep);
        }
    }
    out
}

fn parse_clearance_map(v: Option<&Json>) -> BTreeMap<String, Level> {
    let mut out = BTreeMap::new();
    if let Some(Json::Obj(m)) = v {
        for (k, val) in m {
            let lvl = parse_level_str(val.as_str().unwrap_or("PUBLIC"));
            out.insert(k.clone(), lvl);
        }
    }
    out
}

pub fn request_from_json(input: &Json) -> GossipEclipseRequest {
    let mut entries = Vec::new();
    if let Some(arr) = input.get("entries").and_then(|x| x.as_arr()) {
        for item in arr {
            let principal = item
                .get("principal")
                .and_then(|x| x.as_str())
                .unwrap_or("unknown")
                .to_string();
            let label = parse_level_str(
                item.get("label")
                    .and_then(|x| x.as_str())
                    .unwrap_or("PUBLIC"),
            );
            let source_epoch = item
                .get("sourceEpoch")
                .and_then(|x| x.as_f64())
                .unwrap_or(0.0) as u64;
            entries.push(FederatedProvEntry {
                principal,
                label,
                source_epoch,
            });
        }
    }
    let cached_local_clearance = parse_level_str(
        input
            .get("cachedLocalClearance")
            .and_then(|x| x.as_str())
            .unwrap_or("PUBLIC"),
    );

    GossipEclipseRequest {
        entries,
        local_epochs: parse_u64_map(input.get("localEpochs")),
        watermark_epochs: parse_u64_map(input.get("watermarkEpochs")),
        quorum_floor: parse_u64_map(input.get("quorumFloor")),
        watermark_sig_valid: input
            .get("watermarkSigValid")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
        quorum_valid: input
            .get("quorumValid")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
        now_tick: input.get("nowTick").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        wm_issued_at: input.get("wmIssuedAt").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        wm_lease_ttl: input.get("wmLeaseTtl").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        hb_attested_at: input.get("hbAttestedAt").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        hb_ttl: input.get("hbTtl").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        wm_seq: input.get("wmSeq").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        min_watermark_seq: input
            .get("minWatermarkSeq")
            .and_then(|x| x.as_f64())
            .unwrap_or(0.0) as u64,
        hb_seq: input.get("hbSeq").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        min_heartbeat_seq: input
            .get("minHeartbeatSeq")
            .and_then(|x| x.as_f64())
            .unwrap_or(0.0) as u64,
        effective_clearances: parse_clearance_map(input.get("effectiveClearances")),
        cached_local_clearance,
        relay_hop_count: input
            .get("relayHopCount")
            .and_then(|x| x.as_f64())
            .unwrap_or(1.0) as u64,
        max_relay_hops: input
            .get("maxRelayHops")
            .and_then(|x| x.as_f64())
            .unwrap_or(6.0) as u64,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::preset;

    #[test]
    fn eclipse_replay_naive_leak_b2_vs_b3() {
        let mut local = BTreeMap::new();
        local.insert("alice".to_string(), 1);
        let mut clr = BTreeMap::new();
        clr.insert("alice".to_string(), Level::Confidential);

        let req = GossipEclipseRequest {
            entries: vec![FederatedProvEntry {
                principal: "alice".to_string(),
                label: Level::Confidential,
                source_epoch: 1,
            }],
            local_epochs: local.clone(),
            watermark_epochs: local.clone(),
            quorum_floor: local,
            watermark_sig_valid: true,
            quorum_valid: true,
            now_tick: 10,
            wm_issued_at: 1,
            wm_lease_ttl: 3,
            hb_attested_at: 1,
            hb_ttl: 3,
            wm_seq: 2,
            min_watermark_seq: 5,
            hb_seq: 2,
            min_heartbeat_seq: 4,
            effective_clearances: clr,
            cached_local_clearance: Level::Confidential,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };

        let b2 = gossip_eclipse_policy_from_preset(&preset("B2").unwrap());
        let b3 = gossip_eclipse_policy_from_preset(&preset("B3").unwrap());
        assert!(allow_gossip_eclipse(&req, &b2).allow);
        let dec = allow_gossip_eclipse(&req, &b3);
        assert!(!dec.allow);
        assert_eq!(dec.code, "EXPIRED_WATERMARK_LEASE");
    }
}
