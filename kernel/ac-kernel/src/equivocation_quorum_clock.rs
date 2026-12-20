//! AC-12 / H-34 Equivocation-Resistant Signed Timestamp Samples & Cross-Verifier
//! Median Agreement in Quorum Clocks.
//!
//! Single-semantics implementation matching Lean 4 (lean/AC/EquivocationQuorumClock.lean,
//! T12.1-T12.3) and Node.js agent-message-lab/enforcement/equivocation-quorum-clock.mjs.
//! Remains strictly memory-safe with zero external deps.

use crate::byzantine_quorum_clock::quorum_bound_ok;
use crate::federated_epoch::FederatedProvEntry;
use crate::json::Json;
use crate::{Level, Policy};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedSample {
    pub signer_id: String,
    pub seq: u64,
    pub epoch: u64,
    pub timestamp: u64,
    pub sig_valid: bool,
}

pub fn sorted_sample_timestamps(samples: &[SignedSample]) -> Vec<u64> {
    let mut v: Vec<u64> = samples.iter().map(|s| s.timestamp).collect();
    v.sort_unstable();
    v
}

pub fn sample_median(samples: &[SignedSample]) -> u64 {
    let s = sorted_sample_timestamps(samples);
    if s.is_empty() {
        return 0;
    }
    s[(s.len() - 1) / 2]
}

pub fn sample_dispersion(samples: &[SignedSample], f: u64) -> Option<u64> {
    let s = sorted_sample_timestamps(samples);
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

pub fn distinct_sample_signers(samples: &[SignedSample]) -> bool {
    for (i, s) in samples.iter().enumerate() {
        if samples[..i].iter().any(|t| t.signer_id == s.signer_id) {
            return false;
        }
    }
    true
}

pub fn has_equivocation(samples: &[SignedSample]) -> bool {
    let mut seen: BTreeMap<(&str, u64, u64), u64> = BTreeMap::new();
    for s in samples {
        let key = (s.signer_id.as_str(), s.seq, s.epoch);
        if let Some(&prev) = seen.get(&key) {
            if prev != s.timestamp {
                return true;
            }
        } else {
            seen.insert(key, s.timestamp);
        }
    }
    false
}

pub fn canonical_sample_tuples(samples: &[SignedSample]) -> Vec<(String, u64, u64, u64)> {
    let mut v: Vec<(String, u64, u64, u64)> = samples
        .iter()
        .map(|s| (s.signer_id.clone(), s.seq, s.epoch, s.timestamp))
        .collect();
    v.sort();
    v
}

pub fn views_echo_consistent(view_a: &[SignedSample], view_b: &[SignedSample]) -> bool {
    canonical_sample_tuples(view_a) == canonical_sample_tuples(view_b)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivocationQuorumClockRequest {
    pub entries: Vec<FederatedProvEntry>,
    pub local_epochs: BTreeMap<String, u64>,
    pub watermark_epochs: BTreeMap<String, u64>,
    pub quorum_floor: BTreeMap<String, u64>,
    pub watermark_sig_valid: bool,
    pub quorum_valid: bool,
    pub verifier_a_samples: Vec<SignedSample>,
    pub verifier_b_samples: Vec<SignedSample>,
    pub echo_samples: Vec<SignedSample>,
    pub expected_seq: u64,
    pub expected_epoch: u64,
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
pub struct EquivocationQuorumClockPolicy {
    pub enforce_label_join: bool,
    pub enforce_sample_binding: bool,
    pub enforce_equivocation_echo: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

impl EquivocationQuorumClockPolicy {
    pub const FULL: Self = Self {
        enforce_label_join: true,
        enforce_sample_binding: true,
        enforce_equivocation_echo: true,
        enforce_dispersion_lease: true,
        enforce_seq_epoch_freshness: true,
    };
}

pub fn equivocation_quorum_clock_policy_from_preset(preset: &Policy) -> EquivocationQuorumClockPolicy {
    EquivocationQuorumClockPolicy {
        enforce_label_join: preset.label_join,
        enforce_sample_binding: preset.owner_approval,
        enforce_equivocation_echo: preset.sender_metadata,
        enforce_dispersion_lease: preset.cumulative_ledger,
        enforce_seq_epoch_freshness: preset.latest_epoch,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EquivocationQuorumClockDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn allow_equivocation_quorum_clock(
    req: &EquivocationQuorumClockRequest,
    policy: &EquivocationQuorumClockPolicy,
) -> EquivocationQuorumClockDecision {
    let effective_label = if policy.enforce_label_join {
        req.entries.iter().fold(Level::Public, |acc, e| acc.join(e.label))
    } else {
        req.entries.first().map(|e| e.label).unwrap_or(Level::Public)
    };
    let deny = |code: &'static str| EquivocationQuorumClockDecision {
        allow: false,
        code,
        effective_label,
    };

    if req.entries.is_empty() {
        return deny("EMPTY_PROVENANCE_DIGEST");
    }
    if req.relay_hop_count > req.max_relay_hops {
        return deny("RELAY_HOP_LIMIT_EXCEEDED");
    }

    let view_a = &req.verifier_a_samples;
    let view_b = &req.verifier_b_samples;

    if policy.enforce_sample_binding {
        if !req.watermark_sig_valid {
            return deny("INVALID_WATERMARK_SIGNATURE");
        }
        if !req.quorum_valid {
            return deny("INVALID_QUORUM_ATTESTATION");
        }
        if view_a.iter().chain(view_b.iter()).any(|s| !s.sig_valid) {
            return deny("INVALID_SAMPLE_SIGNATURE");
        }
        if view_a.iter().chain(view_b.iter()).any(|s| s.seq != req.expected_seq) {
            return deny("STALE_SAMPLE_SEQ_REPLAY");
        }
        if view_a.iter().chain(view_b.iter()).any(|s| s.epoch != req.expected_epoch) {
            return deny("STALE_SAMPLE_EPOCH_REPLAY");
        }
        if !distinct_sample_signers(view_a) || !distinct_sample_signers(view_b) {
            return deny("DUPLICATE_SIGNER_BALLOT_STUFFING");
        }
    }

    if policy.enforce_equivocation_echo {
        let mut all = Vec::with_capacity(view_a.len() + view_b.len() + req.echo_samples.len());
        all.extend_from_slice(view_a);
        all.extend_from_slice(view_b);
        all.extend_from_slice(&req.echo_samples);
        if has_equivocation(&all) {
            return deny("BYZANTINE_SIGNER_EQUIVOCATION");
        }
        if !views_echo_consistent(view_a, view_b) {
            return deny("CROSS_VERIFIER_VIEW_DIVERGENCE");
        }
    }

    if policy.enforce_dispersion_lease {
        if !quorum_bound_ok(view_a.len(), req.byzantine_f)
            || !quorum_bound_ok(view_b.len(), req.byzantine_f)
        {
            return deny("QUORUM_UNDERFLOW");
        }
        if req.delta_max > req.max_skew {
            return deny("EXCESSIVE_CLOCK_SKEW_BOUND");
        }
        let cap = 2u64.saturating_mul(req.max_skew);
        match (
            sample_dispersion(view_a, req.byzantine_f),
            sample_dispersion(view_b, req.byzantine_f),
        ) {
            (Some(da), Some(db)) if da <= cap && db <= cap => {}
            _ => return deny("TRIMMED_CORE_DISPERSION_EXCEEDED"),
        }
        let med_a = sample_median(view_a);
        let med_b = sample_median(view_b);
        let fut_lim = req.now_tick.saturating_add(req.delta_max);
        if med_a > fut_lim || med_b > fut_lim {
            return deny("FUTURE_MEDIAN_ANCHOR_BEYOND_SKEW");
        }
        if req.now_tick > med_a.saturating_add(req.wm_lease_ttl).saturating_add(req.delta_max)
            || req.now_tick > med_b.saturating_add(req.wm_lease_ttl).saturating_add(req.delta_max)
        {
            return deny("EXPIRED_MEDIAN_LEASE_BEYOND_SKEW");
        }
        if req.now_tick > med_a.saturating_add(req.hb_ttl).saturating_add(req.delta_max)
            || req.now_tick > med_b.saturating_add(req.hb_ttl).saturating_add(req.delta_max)
        {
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
        let q_ep = if policy.enforce_dispersion_lease {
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

        let clearance = if policy.enforce_seq_epoch_freshness || policy.enforce_dispersion_lease {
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
            return deny("EQUIV_CLEARANCE_DENIED");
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

    EquivocationQuorumClockDecision {
        allow: true,
        code: "ALLOW_EQUIV_RESISTANT_QUORUM_DIGEST",
        effective_label,
    }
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

fn parse_samples(v: Option<&Json>) -> Vec<SignedSample> {
    let mut out = Vec::new();
    if let Some(arr) = v.and_then(|x| x.as_arr()) {
        for item in arr {
            out.push(SignedSample {
                signer_id: item.get("signerId").and_then(|x| x.as_str()).unwrap_or("").to_string(),
                seq: item.get("seq").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
                epoch: item.get("epoch").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
                timestamp: item.get("timestamp").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
                sig_valid: item.get("sigValid").and_then(|x| x.as_bool()).unwrap_or(false),
            });
        }
    }
    out
}

pub fn request_from_json(v: &Json) -> EquivocationQuorumClockRequest {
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
    let u = |k: &str, d: f64| v.get(k).and_then(|x| x.as_f64()).unwrap_or(d) as u64;

    EquivocationQuorumClockRequest {
        entries,
        local_epochs: parse_u64_map(v.get("localEpochs")),
        watermark_epochs: parse_u64_map(v.get("watermarkEpochs")),
        quorum_floor: parse_u64_map(v.get("quorumFloor")),
        watermark_sig_valid: v.get("watermarkSigValid").and_then(|x| x.as_bool()).unwrap_or(false),
        quorum_valid: v.get("quorumValid").and_then(|x| x.as_bool()).unwrap_or(false),
        verifier_a_samples: parse_samples(v.get("verifierASamples")),
        verifier_b_samples: parse_samples(v.get("verifierBSamples")),
        echo_samples: parse_samples(v.get("echoSamples")),
        expected_seq: u("expectedSeq", 0.0),
        expected_epoch: u("expectedEpoch", 0.0),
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
        cached_local_clearance: parse_level_str(
            v.get("cachedLocalClearance").and_then(|x| x.as_str()).unwrap_or("PUBLIC"),
        ),
        relay_hop_count: u("relayHopCount", 1.0),
        max_relay_hops: u("maxRelayHops", 6.0),
    }
}
