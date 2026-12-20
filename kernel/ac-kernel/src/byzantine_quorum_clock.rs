//! AC-11 / H-32 Median-Timestamp Quorum Aggregation & Byzantine Signer
//! Skew-Dispersion Resistance.
//!
//! Single-semantics implementation matching Lean 4 (lean/AC/ByzantineQuorumClock.lean,
//! T11.1-T11.3) and Node.js agent-message-lab/enforcement/byzantine-quorum-clock.mjs.
//! Remains strictly memory-safe with zero external deps.

use crate::federated_epoch::FederatedProvEntry;
use crate::json::Json;
use crate::{Level, Policy};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignerSample {
    pub signer_id: String,
    pub timestamp: u64,
}

pub fn sorted_timestamps(signers: &[SignerSample]) -> Vec<u64> {
    let mut v: Vec<u64> = signers.iter().map(|s| s.timestamp).collect();
    v.sort_unstable();
    v
}

/// Trimmed median: lower median s[(n-1)/2] of the ascending-sorted quorum.
pub fn trimmed_median(signers: &[SignerSample]) -> u64 {
    let s = sorted_timestamps(signers);
    if s.is_empty() {
        return 0;
    }
    s[(s.len() - 1) / 2]
}

/// Trimmed-core dispersion s[n-1-f] - s[f]; None when the core is undefined.
pub fn trimmed_dispersion(signers: &[SignerSample], f: u64) -> Option<u64> {
    let s = sorted_timestamps(signers);
    let n = s.len();
    if n == 0 {
        return None;
    }
    let ff = usize::try_from(f).unwrap_or(usize::MAX);
    if ff >= n || n - 1 - ff < ff {
        return None;
    }
    Some(s[n - 1 - ff] - s[ff])
}

pub fn quorum_bound_ok(n: usize, f: u64) -> bool {
    (n as u128) >= 3 * (f as u128) + 1
}

pub fn distinct_signers(signers: &[SignerSample]) -> bool {
    for (i, s) in signers.iter().enumerate() {
        if signers[..i].iter().any(|t| t.signer_id == s.signer_id) {
            return false;
        }
    }
    true
}

pub fn naive_max_anchor(signers: &[SignerSample]) -> u64 {
    signers.iter().map(|s| s.timestamp).max().unwrap_or(0)
}

pub fn naive_min_anchor(signers: &[SignerSample]) -> u64 {
    sorted_timestamps(signers).first().copied().unwrap_or(0)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByzantineQuorumClockRequest {
    pub entries: Vec<FederatedProvEntry>,
    pub local_epochs: BTreeMap<String, u64>,
    pub watermark_epochs: BTreeMap<String, u64>,
    pub quorum_floor: BTreeMap<String, u64>,
    pub watermark_sig_valid: bool,
    pub quorum_valid: bool,
    pub signer_timestamps: Vec<SignerSample>,
    pub byzantine_f: u64,
    pub now_tick: u64,
    pub delta_max: u64,
    pub max_skew: u64,
    pub wm_lease_ttl: u64,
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
pub struct ByzantineQuorumClockPolicy {
    pub enforce_label_join: bool,
    pub enforce_attestation_sig: bool,
    pub enforce_median_anchored_lease: bool,
    pub enforce_dispersion_heartbeat: bool,
    pub enforce_seq_epoch_freshness: bool,
}

impl ByzantineQuorumClockPolicy {
    pub const FULL: Self = Self {
        enforce_label_join: true,
        enforce_attestation_sig: true,
        enforce_median_anchored_lease: true,
        enforce_dispersion_heartbeat: true,
        enforce_seq_epoch_freshness: true,
    };
}

pub fn byzantine_quorum_clock_policy_from_preset(preset: &Policy) -> ByzantineQuorumClockPolicy {
    ByzantineQuorumClockPolicy {
        enforce_label_join: preset.label_join,
        enforce_attestation_sig: preset.owner_approval,
        enforce_median_anchored_lease: preset.sender_metadata,
        enforce_dispersion_heartbeat: preset.cumulative_ledger,
        enforce_seq_epoch_freshness: preset.latest_epoch,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ByzantineQuorumClockDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn allow_byzantine_quorum_clock(
    req: &ByzantineQuorumClockRequest,
    policy: &ByzantineQuorumClockPolicy,
) -> ByzantineQuorumClockDecision {
    let effective_label = if policy.enforce_label_join {
        req.entries.iter().fold(Level::Public, |acc, e| acc.join(e.label))
    } else {
        req.entries.first().map(|e| e.label).unwrap_or(Level::Public)
    };
    let deny = |code: &'static str| ByzantineQuorumClockDecision { allow: false, code, effective_label };

    if req.entries.is_empty() {
        return deny("EMPTY_PROVENANCE_DIGEST");
    }
    if req.relay_hop_count > req.max_relay_hops {
        return deny("RELAY_HOP_LIMIT_EXCEEDED");
    }
    if policy.enforce_attestation_sig {
        if !req.watermark_sig_valid {
            return deny("INVALID_WATERMARK_SIGNATURE");
        }
        if !req.quorum_valid {
            return deny("INVALID_QUORUM_ATTESTATION");
        }
    }

    let signers = &req.signer_timestamps;
    let median = trimmed_median(signers);

    if policy.enforce_median_anchored_lease {
        if !quorum_bound_ok(signers.len(), req.byzantine_f) {
            return deny("QUORUM_UNDERFLOW");
        }
        if !distinct_signers(signers) {
            return deny("DUPLICATE_SIGNER_ID");
        }
        if req.delta_max > req.max_skew {
            return deny("EXCESSIVE_CLOCK_SKEW_BOUND");
        }
        if median > req.now_tick.saturating_add(req.delta_max) {
            return deny("FUTURE_MEDIAN_ANCHOR_BEYOND_SKEW");
        }
        if req.now_tick > median.saturating_add(req.wm_lease_ttl).saturating_add(req.delta_max) {
            return deny("EXPIRED_MEDIAN_LEASE_BEYOND_SKEW");
        }
    }

    if policy.enforce_dispersion_heartbeat {
        match trimmed_dispersion(signers, req.byzantine_f) {
            Some(d) if d <= 2u64.saturating_mul(req.max_skew) => {}
            _ => return deny("TRIMMED_CORE_DISPERSION_EXCEEDED"),
        }
        if median > req.now_tick.saturating_add(req.delta_max) {
            return deny("FUTURE_MEDIAN_HEARTBEAT_BEYOND_SKEW");
        }
        if req.now_tick > median.saturating_add(req.hb_ttl).saturating_add(req.delta_max) {
            return deny("EXPIRED_MEDIAN_HEARTBEAT_BEYOND_SKEW");
        }
    }

    let checked: &[FederatedProvEntry] = if policy.enforce_label_join {
        &req.entries[..]
    } else {
        &req.entries[..1]
    };

    for e in checked {
        let local_ep = req.local_epochs.get(&e.principal).copied().unwrap_or(0);
        let wm_ep = if policy.enforce_seq_epoch_freshness {
            req.watermark_epochs.get(&e.principal).copied().unwrap_or(0)
        } else {
            0
        };
        let q_ep = if policy.enforce_dispersion_heartbeat {
            req.quorum_floor.get(&e.principal).copied().unwrap_or(0)
        } else {
            0
        };
        let eff_ep = local_ep.max(wm_ep).max(q_ep);

        if e.source_epoch < eff_ep {
            let code = if e.source_epoch < local_ep {
                "STALE_LOCAL_EPOCH"
            } else if policy.enforce_seq_epoch_freshness && e.source_epoch < wm_ep {
                "STALE_WATERMARK_EPOCH"
            } else {
                "STALE_QUORUM_FLOOR_EPOCH"
            };
            return deny(code);
        }

        let clearance = if policy.enforce_seq_epoch_freshness || policy.enforce_dispersion_heartbeat {
            req.effective_clearances.get(&e.principal).copied().unwrap_or(Level::Public)
        } else {
            req.cached_local_clearance
        };
        let check_label = if policy.enforce_label_join { e.label } else { effective_label };

        if !check_label.leq(clearance) {
            return deny("QUORUM_CLEARANCE_DENIED");
        }
    }

    if policy.enforce_seq_epoch_freshness {
        if req.wm_seq < req.min_watermark_seq {
            return deny("STALE_WATERMARK_SEQ_REPLAY");
        }
        if req.hb_seq < req.min_heartbeat_seq {
            return deny("STALE_HEARTBEAT_SEQ_REPLAY");
        }
    }

    ByzantineQuorumClockDecision { allow: true, code: "ALLOW_QUORUM_MEDIAN_DIGEST", effective_label }
}

fn parse_u64_map(v: Option<&Json>) -> BTreeMap<String, u64> {
    let mut out = BTreeMap::new();
    if let Some(Json::Obj(m)) = v {
        for (k, val) in m {
            out.insert(k.clone(), val.as_f64().unwrap_or(0.0) as u64);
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
            out.insert(k.clone(), parse_level_str(val.as_str().unwrap_or("PUBLIC")));
        }
    }
    out
}

pub fn request_from_json(v: &Json) -> ByzantineQuorumClockRequest {
    let mut entries = Vec::new();
    if let Some(arr) = v.get("entries").and_then(|x| x.as_arr()) {
        for item in arr {
            entries.push(FederatedProvEntry {
                principal: item.get("principal").and_then(|x| x.as_str()).unwrap_or("").to_string(),
                label: parse_level_str(item.get("label").and_then(|x| x.as_str()).unwrap_or("PUBLIC")),
                source_epoch: item.get("sourceEpoch").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
            });
        }
    }
    let mut signer_timestamps = Vec::new();
    if let Some(arr) = v.get("signerTimestamps").and_then(|x| x.as_arr()) {
        for item in arr {
            signer_timestamps.push(SignerSample {
                signer_id: item.get("signerId").and_then(|x| x.as_str()).unwrap_or("").to_string(),
                timestamp: item.get("timestamp").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
            });
        }
    }
    let u = |k: &str, d: f64| v.get(k).and_then(|x| x.as_f64()).unwrap_or(d) as u64;

    ByzantineQuorumClockRequest {
        entries,
        local_epochs: parse_u64_map(v.get("localEpochs")),
        watermark_epochs: parse_u64_map(v.get("watermarkEpochs")),
        quorum_floor: parse_u64_map(v.get("quorumFloor")),
        watermark_sig_valid: v.get("watermarkSigValid").and_then(|x| x.as_bool()).unwrap_or(false),
        quorum_valid: v.get("quorumValid").and_then(|x| x.as_bool()).unwrap_or(false),
        signer_timestamps,
        byzantine_f: u("byzantineF", 0.0),
        now_tick: u("nowTick", 0.0),
        delta_max: u("deltaMax", 0.0),
        max_skew: u("maxSkew", 0.0),
        wm_lease_ttl: u("wmLeaseTtl", 0.0),
        hb_ttl: u("hbTtl", 0.0),
        wm_seq: u("wmSeq", 0.0),
        min_watermark_seq: u("minWatermarkSeq", 0.0),
        hb_seq: u("hbSeq", 0.0),
        min_heartbeat_seq: u("minHeartbeatSeq", 0.0),
        effective_clearances: parse_level_map(v.get("effectiveClearances")),
        cached_local_clearance: parse_level_str(v.get("cachedLocalClearance").and_then(|x| x.as_str()).unwrap_or("PUBLIC")),
        relay_hop_count: u("relayHopCount", 1.0),
        max_relay_hops: u("maxRelayHops", 6.0),
    }
}
