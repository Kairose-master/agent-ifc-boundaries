//! AC-10 / H-28 Clock-Skew-Tolerant Bounded Leases & Drift-Aware Quorum
//! Heartbeat Windows under Asynchronous Relays.
//!
//! Single-semantics implementation matching Lean 4 (`lean/AC/ClockSkewLease.lean`,
//! T10.1–T10.3) and Node.js `agent-message-lab/enforcement/clock-skew-lease.mjs`.
//! Remains strictly memory-safe (`#![forbid(unsafe_code)]`) with zero external deps.

use crate::federated_epoch::FederatedProvEntry;
use crate::json::Json;
use crate::{Level, Policy};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HlcTimestamp {
    pub physical: u64,
    pub logical: u64,
}

impl HlcTimestamp {
    pub const ZERO: Self = Self {
        physical: 0,
        logical: 0,
    };
}

pub fn hlc_lt(a: HlcTimestamp, b: HlcTimestamp) -> bool {
    a.physical < b.physical || (a.physical == b.physical && a.logical < b.logical)
}

pub fn hlc_le(a: HlcTimestamp, b: HlcTimestamp) -> bool {
    a.physical < b.physical || (a.physical == b.physical && a.logical <= b.logical)
}

pub fn hlc_max(a: HlcTimestamp, b: HlcTimestamp) -> HlcTimestamp {
    if hlc_le(a, b) {
        b
    } else {
        a
    }
}

pub fn hlc_advance(local: HlcTimestamp, remote: HlcTimestamp, now_tick: u64) -> HlcTimestamp {
    let max_phys = now_tick.max(local.physical).max(remote.physical);
    if max_phys == local.physical && max_phys == remote.physical {
        HlcTimestamp {
            physical: max_phys,
            logical: local.logical.max(remote.logical).saturating_add(1),
        }
    } else if max_phys == local.physical {
        HlcTimestamp {
            physical: max_phys,
            logical: local.logical.saturating_add(1),
        }
    } else if max_phys == remote.physical {
        HlcTimestamp {
            physical: max_phys,
            logical: remote.logical.saturating_add(1),
        }
    } else {
        HlcTimestamp {
            physical: max_phys,
            logical: 0,
        }
    }
}

pub fn skew_lease_fresh(issued_at: u64, ttl: u64, now_tick: u64, delta_max: u64) -> bool {
    issued_at <= now_tick.saturating_add(delta_max)
        && now_tick <= issued_at.saturating_add(ttl).saturating_add(delta_max)
}

pub fn hlc_drift_bounded(ts: HlcTimestamp, now_tick: u64, delta_max: u64) -> bool {
    ts.physical <= now_tick.saturating_add(delta_max)
        && now_tick <= ts.physical.saturating_add(delta_max)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClockSkewLeaseRequest {
    pub entries: Vec<FederatedProvEntry>,
    pub local_epochs: BTreeMap<String, u64>,
    pub watermark_epochs: BTreeMap<String, u64>,
    pub quorum_floor: BTreeMap<String, u64>,
    pub watermark_sig_valid: bool,
    pub quorum_valid: bool,
    pub now_tick: u64,
    pub delta_max: u64,
    pub max_skew: u64,
    pub wm_issued_at: u64,
    pub wm_lease_ttl: u64,
    pub hb_attested_at: u64,
    pub hb_ttl: u64,
    pub wm_seq: u64,
    pub min_watermark_seq: u64,
    pub hb_seq: u64,
    pub min_heartbeat_seq: u64,
    pub wm_hlc: HlcTimestamp,
    pub min_wm_hlc: HlcTimestamp,
    pub hb_hlc: HlcTimestamp,
    pub min_hb_hlc: HlcTimestamp,
    pub effective_clearances: BTreeMap<String, Level>,
    pub cached_local_clearance: Level,
    pub relay_hop_count: u64,
    pub max_relay_hops: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockSkewLeasePolicy {
    pub enforce_label_join: bool,
    pub enforce_attestation_sig: bool,
    pub enforce_skew_bounded_lease: bool,
    pub enforce_heartbeat_drift_window: bool,
    pub enforce_hlc_anti_replay: bool,
}

impl ClockSkewLeasePolicy {
    pub const FULL: Self = Self {
        enforce_label_join: true,
        enforce_attestation_sig: true,
        enforce_skew_bounded_lease: true,
        enforce_heartbeat_drift_window: true,
        enforce_hlc_anti_replay: true,
    };
}

pub fn clock_skew_lease_policy_from_preset(preset: &Policy) -> ClockSkewLeasePolicy {
    ClockSkewLeasePolicy {
        enforce_label_join: preset.label_join,
        enforce_attestation_sig: preset.owner_approval,
        enforce_skew_bounded_lease: preset.sender_metadata,
        enforce_heartbeat_drift_window: preset.cumulative_ledger,
        enforce_hlc_anti_replay: preset.latest_epoch,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockSkewLeaseDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn advance_skew_replay_state(
    min_wm_seq: u64,
    min_hb_seq: u64,
    min_wm_hlc: HlcTimestamp,
    min_hb_hlc: HlcTimestamp,
    wm_seq: u64,
    hb_seq: u64,
    wm_hlc: HlcTimestamp,
    hb_hlc: HlcTimestamp,
) -> (u64, u64, HlcTimestamp, HlcTimestamp) {
    (
        min_wm_seq.max(wm_seq),
        min_hb_seq.max(hb_seq),
        hlc_max(min_wm_hlc, wm_hlc),
        hlc_max(min_hb_hlc, hb_hlc),
    )
}

pub fn allow_clock_skew_lease(
    req: &ClockSkewLeaseRequest,
    policy: &ClockSkewLeasePolicy,
) -> ClockSkewLeaseDecision {
    let effective_label = if policy.enforce_label_join {
        req.entries
            .iter()
            .fold(Level::Public, |acc, e| acc.join(e.label))
    } else {
        req.entries
            .first()
            .map(|e| e.label)
            .unwrap_or(Level::Public)
    };

    if req.entries.is_empty() {
        return ClockSkewLeaseDecision {
            allow: false,
            code: "EMPTY_PROVENANCE_DIGEST",
            effective_label,
        };
    }

    if req.relay_hop_count > req.max_relay_hops {
        return ClockSkewLeaseDecision {
            allow: false,
            code: "RELAY_HOP_LIMIT_EXCEEDED",
            effective_label,
        };
    }

    if policy.enforce_attestation_sig {
        if !req.watermark_sig_valid {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "INVALID_WATERMARK_SIGNATURE",
                effective_label,
            };
        }
        if !req.quorum_valid {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "INVALID_QUORUM_ATTESTATION",
                effective_label,
            };
        }
    }

    if policy.enforce_skew_bounded_lease {
        if req.delta_max > req.max_skew {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "EXCESSIVE_CLOCK_SKEW_BOUND",
                effective_label,
            };
        }
        if req.wm_issued_at > req.now_tick.saturating_add(req.delta_max) {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "FUTURE_WATERMARK_BEYOND_SKEW",
                effective_label,
            };
        }
        if req.now_tick
            > req
                .wm_issued_at
                .saturating_add(req.wm_lease_ttl)
                .saturating_add(req.delta_max)
        {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "EXPIRED_WATERMARK_BEYOND_SKEW",
                effective_label,
            };
        }
    }

    if policy.enforce_heartbeat_drift_window {
        if req.hb_attested_at > req.now_tick.saturating_add(req.delta_max) {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "FUTURE_HEARTBEAT_BEYOND_SKEW",
                effective_label,
            };
        }
        if req.now_tick
            > req
                .hb_attested_at
                .saturating_add(req.hb_ttl)
                .saturating_add(req.delta_max)
        {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "EXPIRED_HEARTBEAT_BEYOND_SKEW",
                effective_label,
            };
        }
        if !hlc_drift_bounded(req.wm_hlc, req.now_tick, req.delta_max) {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "WM_HLC_DRIFT_EXCEEDED",
                effective_label,
            };
        }
        if !hlc_drift_bounded(req.hb_hlc, req.now_tick, req.delta_max) {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "HB_HLC_DRIFT_EXCEEDED",
                effective_label,
            };
        }
    }

    if policy.enforce_hlc_anti_replay {
        if req.wm_seq < req.min_watermark_seq {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "STALE_WATERMARK_SEQ_REPLAY",
                effective_label,
            };
        }
        if req.hb_seq < req.min_heartbeat_seq {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "STALE_HEARTBEAT_SEQ_REPLAY",
                effective_label,
            };
        }
        if !hlc_le(req.min_wm_hlc, req.wm_hlc) {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "STALE_WM_HLC_REPLAY",
                effective_label,
            };
        }
        if !hlc_le(req.min_hb_hlc, req.hb_hlc) {
            return ClockSkewLeaseDecision {
                allow: false,
                code: "STALE_HB_HLC_REPLAY",
                effective_label,
            };
        }
    }

    let checked = if policy.enforce_label_join {
        &req.entries[..]
    } else {
        &req.entries[..1]
    };

    for e in checked {
        let local_ep = req.local_epochs.get(&e.principal).copied().unwrap_or(0);
        let wm_ep = if policy.enforce_hlc_anti_replay {
            req.watermark_epochs.get(&e.principal).copied().unwrap_or(0)
        } else {
            0
        };
        let q_ep = if policy.enforce_heartbeat_drift_window {
            req.quorum_floor.get(&e.principal).copied().unwrap_or(0)
        } else {
            0
        };
        let eff_ep = local_ep.max(wm_ep).max(q_ep);

        if e.source_epoch < eff_ep {
            let code = if e.source_epoch < local_ep {
                "STALE_LOCAL_EPOCH"
            } else if policy.enforce_hlc_anti_replay && e.source_epoch < wm_ep {
                "STALE_WATERMARK_EPOCH"
            } else {
                "STALE_QUORUM_FLOOR_EPOCH"
            };
            return ClockSkewLeaseDecision {
                allow: false,
                code,
                effective_label,
            };
        }

        let clearance = if policy.enforce_hlc_anti_replay || policy.enforce_heartbeat_drift_window {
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
            return ClockSkewLeaseDecision {
                allow: false,
                code: "SKEW_CLEARANCE_DENIED",
                effective_label,
            };
        }
    }

    ClockSkewLeaseDecision {
        allow: true,
        code: "ALLOW_SKEW_SAFE_DIGEST",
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

fn parse_level_str(s: &str) -> Level {
    match s {
        "PUBLIC" => Level::Public,
        "INTERNAL" => Level::Internal,
        "CONFIDENTIAL" => Level::Confidential,
        "SECRET" => Level::Secret,
        _ => Level::Public,
    }
}

fn parse_level_map(v: Option<&Json>) -> BTreeMap<String, Level> {
    let mut out = BTreeMap::new();
    if let Some(Json::Obj(m)) = v {
        for (k, val) in m {
            let lvl = parse_level_str(val.as_str().unwrap_or("PUBLIC"));
            out.insert(k.clone(), lvl);
        }
    }
    out
}

fn parse_hlc(v: Option<&Json>) -> HlcTimestamp {
    let physical = v
        .and_then(|o| o.get("physical"))
        .and_then(|x| x.as_f64())
        .unwrap_or(0.0) as u64;
    let logical = v
        .and_then(|o| o.get("logical"))
        .and_then(|x| x.as_f64())
        .unwrap_or(0.0) as u64;
    HlcTimestamp { physical, logical }
}

pub fn request_from_json(v: &Json) -> ClockSkewLeaseRequest {
    let mut entries = Vec::new();
    if let Some(arr) = v.get("entries").and_then(|x| x.as_arr()) {
        for item in arr {
            let principal = item
                .get("principal")
                .and_then(|x| x.as_str())
                .unwrap_or("")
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

    ClockSkewLeaseRequest {
        entries,
        local_epochs: parse_u64_map(v.get("localEpochs")),
        watermark_epochs: parse_u64_map(v.get("watermarkEpochs")),
        quorum_floor: parse_u64_map(v.get("quorumFloor")),
        watermark_sig_valid: v
            .get("watermarkSigValid")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
        quorum_valid: v
            .get("quorumValid")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
        now_tick: v.get("nowTick").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        delta_max: v.get("deltaMax").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        max_skew: v.get("maxSkew").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        wm_issued_at: v.get("wmIssuedAt").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        wm_lease_ttl: v.get("wmLeaseTtl").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        hb_attested_at: v
            .get("hbAttestedAt")
            .and_then(|x| x.as_f64())
            .unwrap_or(0.0) as u64,
        hb_ttl: v.get("hbTtl").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        wm_seq: v.get("wmSeq").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        min_watermark_seq: v
            .get("minWatermarkSeq")
            .and_then(|x| x.as_f64())
            .unwrap_or(0.0) as u64,
        hb_seq: v.get("hbSeq").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        min_heartbeat_seq: v
            .get("minHeartbeatSeq")
            .and_then(|x| x.as_f64())
            .unwrap_or(0.0) as u64,
        wm_hlc: parse_hlc(v.get("wmHlc")),
        min_wm_hlc: parse_hlc(v.get("minWmHlc")),
        hb_hlc: parse_hlc(v.get("hbHlc")),
        min_hb_hlc: parse_hlc(v.get("minHbHlc")),
        effective_clearances: parse_level_map(v.get("effectiveClearances")),
        cached_local_clearance: parse_level_str(
            v.get("cachedLocalClearance")
                .and_then(|x| x.as_str())
                .unwrap_or("PUBLIC"),
        ),
        relay_hop_count: v
            .get("relayHopCount")
            .and_then(|x| x.as_f64())
            .unwrap_or(1.0) as u64,
        max_relay_hops: v
            .get("maxRelayHops")
            .and_then(|x| x.as_f64())
            .unwrap_or(6.0) as u64,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn t10_1a_and_t10_1b_witnesses() {
        let mut ep = BTreeMap::new();
        ep.insert("alice".to_string(), 1);
        let mut clr = BTreeMap::new();
        clr.insert("alice".to_string(), Level::Confidential);

        let honest_skew = ClockSkewLeaseRequest {
            entries: vec![FederatedProvEntry {
                principal: "alice".to_string(),
                label: Level::Confidential,
                source_epoch: 1,
            }],
            local_epochs: ep.clone(),
            watermark_epochs: ep.clone(),
            quorum_floor: ep,
            watermark_sig_valid: true,
            quorum_valid: true,
            now_tick: 100,
            delta_max: 5,
            max_skew: 10,
            wm_issued_at: 105,
            wm_lease_ttl: 20,
            hb_attested_at: 104,
            hb_ttl: 20,
            wm_seq: 10,
            min_watermark_seq: 10,
            hb_seq: 10,
            min_heartbeat_seq: 10,
            wm_hlc: HlcTimestamp { physical: 105, logical: 1 },
            min_wm_hlc: HlcTimestamp { physical: 100, logical: 0 },
            hb_hlc: HlcTimestamp { physical: 104, logical: 1 },
            min_hb_hlc: HlcTimestamp { physical: 100, logical: 0 },
            effective_clearances: clr,
            cached_local_clearance: Level::Confidential,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };
        let dec = allow_clock_skew_lease(&honest_skew, &ClockSkewLeasePolicy::FULL);
        assert!(dec.allow);
        assert_eq!(dec.code, "ALLOW_SKEW_SAFE_DIGEST");

        let excessive = ClockSkewLeaseRequest {
            now_tick: 200,
            delta_max: 100,
            max_skew: 5,
            wm_issued_at: 90,
            ..honest_skew
        };
        let dec2 = allow_clock_skew_lease(&excessive, &ClockSkewLeasePolicy::FULL);
        assert!(!dec2.allow);
        assert_eq!(dec2.code, "EXCESSIVE_CLOCK_SKEW_BOUND");
    }
}
