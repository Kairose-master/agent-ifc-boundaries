//! AC-19 / H-55 Transitive Multi-Shard Bridge Paths & k-Shard Joint-Seal
//! Composition (T19.1-T19.3, AML-019).
//!
//! Single-semantics Rust implementation matching Lean 4 (lean/AC/TransitiveShardBridge.lean)
//! and Node (agent-message-lab/enforcement/transitive-shard-bridge.mjs).
//! Strictly memory-safe (#![forbid(unsafe_code)]) with 0 external dependencies.

use crate::checkpoint_advance::{
    allow_checkpoint_advance, checkpoint_advance_policy_from_preset,
    request_from_json as ca_request_from_json, CheckpointAdvanceRequest,
};
use crate::equivocation_quorum_clock::{
    allow_equivocation_quorum_clock, equivocation_quorum_clock_policy_from_preset,
    EquivocationQuorumClockRequest,
};
use crate::json::Json;
use crate::{Level, Policy};

pub const PATH_DIGEST_BASE: f64 = 31.0;

#[derive(Clone, Debug, PartialEq)]
pub struct BridgeHop {
    pub source_shard_id: f64,
    pub dest_shard_id: f64,
    pub origin_epoch: f64,
    pub issued_at_epoch: f64,
    pub source_anchor_epoch: f64,
    pub dest_anchor_epoch: f64,
    pub source_anchor_hash: f64,
    pub dest_anchor_hash: f64,
    pub provenance_digest: f64,
    pub inbound_digest: f64,
    pub signer_id: f64,
    pub signer_retired: bool,
    pub signer_retired_at_epoch: f64,
    pub signer_slashed: bool,
    pub receipt_verified: bool,
    pub non_equivocation: bool,
    pub label_consistent: bool,
    pub quorum_signatures: f64,
    pub quorum_threshold: f64,
    pub roster_size: f64,
}

impl BridgeHop {
    fn empty() -> Self {
        BridgeHop {
            source_shard_id: 0.0,
            dest_shard_id: 0.0,
            origin_epoch: 0.0,
            issued_at_epoch: 0.0,
            source_anchor_epoch: 0.0,
            dest_anchor_epoch: 0.0,
            source_anchor_hash: 0.0,
            dest_anchor_hash: 0.0,
            provenance_digest: 0.0,
            inbound_digest: 0.0,
            signer_id: 0.0,
            signer_retired: false,
            signer_retired_at_epoch: 0.0,
            signer_slashed: false,
            receipt_verified: false,
            non_equivocation: false,
            label_consistent: false,
            quorum_signatures: 0.0,
            quorum_threshold: 0.0,
            roster_size: 0.0,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct PathSeal {
    pub path_seal_epoch: f64,
    pub sealed_path_digest: f64,
    pub sealed_shard_count: f64,
    pub sealed_floors: Option<Vec<f64>>,
}

#[derive(Clone, Debug)]
pub struct PathShard {
    pub shard_id: f64,
    pub unbonding_floor: f64,
    pub local: CheckpointAdvanceRequest,
    pub cert_new_checkpoint_epoch: f64,
    pub cert_certified_at_epoch: f64,
    pub cert_compacted_anchor_hash: f64,
}

#[derive(Clone, Debug)]
pub struct TransitiveShardBridgeRequest {
    pub base_entries_empty: bool,
    pub base_relay_hop_count: f64,
    pub base_max_relay_hops: f64,
    pub base_probe: EquivocationQuorumClockRequest,
    pub current_epoch: f64,
    pub shards: Vec<PathShard>,
    pub shards_b: Vec<PathShard>,
    pub hops: Vec<BridgeHop>,
    pub hops_b: Vec<BridgeHop>,
    pub seal: PathSeal,
    pub seal_b: PathSeal,
}

#[derive(Clone, Copy, Debug)]
pub struct TransitiveBridgePolicy {
    pub enforce_label_join: bool,
    pub enforce_chain_authorization: bool,
    pub enforce_joint_consistency: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

pub struct TransitiveBridgeDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn transitive_bridge_policy_from_preset(p: &Policy) -> TransitiveBridgePolicy {
    TransitiveBridgePolicy {
        enforce_label_join: p.label_join,
        enforce_chain_authorization: p.owner_approval,
        enforce_joint_consistency: p.sender_metadata,
        enforce_dispersion_lease: p.cumulative_ledger,
        enforce_seq_epoch_freshness: p.latest_epoch,
    }
}

/// Per-shard unbonding deadline: the origin shard uses the relayed origin epoch.
pub fn shard_deadline(shards: &[PathShard], hops: &[BridgeHop], i: usize) -> f64 {
    let floor = shards.get(i).map(|s| s.unbonding_floor).unwrap_or(0.0);
    if i == 0 {
        hops.first().map(|h| h.origin_epoch).unwrap_or(0.0) + floor
    } else {
        shards.get(i).map(|s| s.cert_new_checkpoint_epoch).unwrap_or(0.0) + floor
    }
}

/// Inductive path-seal accumulator: acc_0 = d_0, acc_i = min(acc_{i-1}, d_i).
pub fn path_joint_deadline(shards: &[PathShard], hops: &[BridgeHop]) -> f64 {
    let k = shards.len();
    if k == 0 {
        return 0.0;
    }
    let mut acc = shard_deadline(shards, hops, 0);
    for i in 1..k {
        acc = acc.min(shard_deadline(shards, hops, i));
    }
    acc
}

/// Endpoint-only deadline (the unsound shortcut refuted by T19.1).
pub fn endpoint_only_deadline(shards: &[PathShard], hops: &[BridgeHop]) -> f64 {
    let k = shards.len();
    if k == 0 {
        return 0.0;
    }
    shard_deadline(shards, hops, 0).min(shard_deadline(shards, hops, k - 1))
}

/// Inductive digest fold over the hops.
pub fn path_digest_fold(hops: &[BridgeHop]) -> f64 {
    let mut acc = 0.0;
    for (i, h) in hops.iter().enumerate() {
        acc = if i == 0 {
            h.provenance_digest
        } else {
            PATH_DIGEST_BASE * acc + h.provenance_digest
        };
    }
    acc
}

fn quorum_certified(h: &BridgeHop) -> bool {
    let qt = h.quorum_threshold;
    let rs = h.roster_size;
    let qs = h.quorum_signatures;
    qt > 0.0 && qt <= rs && 3.0 * qt > 2.0 * rs && qs >= qt
}

fn shards_match(a: &[PathShard], b: &[PathShard]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| x.shard_id == y.shard_id && x.unbonding_floor == y.unbonding_floor)
}

fn seals_match(a: &PathSeal, b: &PathSeal) -> bool {
    a.path_seal_epoch == b.path_seal_epoch
        && a.sealed_path_digest == b.sealed_path_digest
        && a.sealed_shard_count == b.sealed_shard_count
        && a.sealed_floors == b.sealed_floors
}

pub fn allow_transitive_shard_bridge(
    req: &TransitiveShardBridgeRequest,
    policy: &TransitiveBridgePolicy,
) -> TransitiveBridgeDecision {
    let base_preset = Policy {
        label_join: policy.enforce_label_join,
        owner_approval: policy.enforce_chain_authorization,
        sender_metadata: policy.enforce_joint_consistency,
        cumulative_ledger: policy.enforce_dispersion_lease,
        latest_epoch: policy.enforce_seq_epoch_freshness,
        gate_enabled: true,
        id: "AC19",
    };
    let inner_policy = equivocation_quorum_clock_policy_from_preset(&base_preset);
    let ca_policy = checkpoint_advance_policy_from_preset(&base_preset);

    let probe = allow_equivocation_quorum_clock(&req.base_probe, &inner_policy);
    let effective_label = probe.effective_label;
    let deny = |code: &'static str| TransitiveBridgeDecision {
        allow: false,
        code,
        effective_label,
    };

    if req.base_entries_empty {
        return deny("EMPTY_PROVENANCE_DIGEST");
    }
    if req.base_relay_hop_count > req.base_max_relay_hops {
        return deny("RELAY_HOP_LIMIT_EXCEEDED");
    }

    let shards = &req.shards;
    let hops = &req.hops;
    let seal = &req.seal;
    let k = shards.len();

    // A3: cross-view consistency, well-formedness, identity separation, hop chaining
    if policy.enforce_joint_consistency {
        if !shards_match(shards, &req.shards_b)
            || hops != &req.hops_b
            || !seals_match(seal, &req.seal_b)
        {
            return deny("TRANSITIVE_BRIDGE_PATH_DIVERGENCE");
        }
        if k < 2 || hops.len() + 1 != k || seal.sealed_shard_count != k as f64 {
            return deny("PATH_STRUCTURE_INVALID");
        }
        let mut distinct = true;
        for i in 0..k {
            for j in (i + 1)..k {
                if shards[i].shard_id == shards[j].shard_id {
                    distinct = false;
                }
            }
        }
        if !distinct {
            return deny("SHARD_ID_COLLISION");
        }
        for i in 1..hops.len() {
            if hops[i].source_shard_id != hops[i - 1].dest_shard_id
                || hops[i].inbound_digest != hops[i - 1].provenance_digest
            {
                return deny("TRANSITIVE_HOP_CHAIN_BROKEN");
            }
        }
    }

    // Shard-local AC-17 advances, each under its own unbonding floor (T19.1)
    let mut last_label: Option<Level> = None;
    for s in shards {
        let res = allow_checkpoint_advance(&s.local, &ca_policy);
        if !res.allow {
            return deny("SHARD_LOCAL_ADVANCE_REJECTED");
        }
        last_label = Some(res.effective_label);
    }

    // A1: hop label consistency
    if policy.enforce_label_join {
        for h in hops {
            if !h.label_consistent {
                return deny("HOP_LABEL_INCONSISTENT");
            }
        }
    }

    // A2: verification, quorum, non-equivocation, slashing (T19.1)
    if policy.enforce_chain_authorization {
        if hops.iter().any(|h| !h.receipt_verified) {
            return deny("BRIDGE_HOP_UNVERIFIED");
        }
        if hops.iter().any(|h| !quorum_certified(h)) {
            return deny("BRIDGE_HOP_QUORUM_UNCERTIFIED");
        }
        if hops.iter().any(|h| !h.non_equivocation) {
            return deny("BRIDGE_HOP_EQUIVOCATION");
        }
        if hops.iter().any(|h| h.signer_slashed) {
            return deny("SLASHED_HOP_SIGNER");
        }
    }

    // A4: adjacent anchor binding & inductive path-seal commitment (T19.2)
    if policy.enforce_dispersion_lease {
        for (i, h) in hops.iter().enumerate() {
            let (src, dst) = match (shards.get(i), shards.get(i + 1)) {
                (Some(a), Some(b)) => (a, b),
                _ => return deny("BRIDGE_HOP_ANCHOR_MISMATCH"),
            };
            if h.source_shard_id != src.shard_id
                || h.dest_shard_id != dst.shard_id
                || h.source_anchor_epoch != src.cert_new_checkpoint_epoch
                || h.dest_anchor_epoch != dst.cert_new_checkpoint_epoch
                || h.source_anchor_hash != src.cert_compacted_anchor_hash
                || h.dest_anchor_hash != dst.cert_compacted_anchor_hash
            {
                return deny("BRIDGE_HOP_ANCHOR_MISMATCH");
            }
        }
        let floors_ok = match &seal.sealed_floors {
            Some(f) => {
                f.len() == k
                    && f.iter()
                        .zip(shards.iter())
                        .all(|(x, s)| *x == s.unbonding_floor)
            }
            None => false,
        };
        if seal.sealed_path_digest != path_digest_fold(hops) || !floors_ok {
            return deny("PATH_SEAL_DIGEST_MISMATCH");
        }
    }

    // A5: origin liveness, seal ordering, path joint deadline, retired hop signer (T19.1)
    if policy.enforce_seq_epoch_freshness {
        let origin = hops.first().map(|h| h.origin_epoch).unwrap_or(0.0);
        let anchor0 = shards
            .first()
            .map(|s| s.cert_new_checkpoint_epoch)
            .unwrap_or(0.0);
        if origin < anchor0 {
            return deny("STALE_ORIGIN_EPOCH");
        }
        if hops.iter().skip(1).any(|h| h.origin_epoch != origin) {
            return deny("STALE_ORIGIN_EPOCH");
        }
        let ps = seal.path_seal_epoch;
        if shards.iter().any(|s| ps < s.cert_certified_at_epoch) {
            return deny("PATH_SEAL_EPOCH_OUT_OF_ORDER");
        }
        if hops.iter().any(|h| ps < h.issued_at_epoch) {
            return deny("PATH_SEAL_EPOCH_OUT_OF_ORDER");
        }
        if ps > req.current_epoch {
            return deny("PATH_SEAL_EPOCH_OUT_OF_ORDER");
        }
        if ps > path_joint_deadline(shards, hops) {
            return deny("PATH_JOINT_UNBONDING_DEADLINE_EXCEEDED");
        }
        for (i, h) in hops.iter().enumerate() {
            if h.signer_retired {
                let retired_at = h.signer_retired_at_epoch;
                let floor = shards.get(i).map(|s| s.unbonding_floor).unwrap_or(0.0);
                if h.issued_at_epoch > retired_at || ps > retired_at + floor {
                    return deny("RETIRED_HOP_SIGNER_TRANSITIVE_FORGERY");
                }
            }
        }
    }

    TransitiveBridgeDecision {
        allow: true,
        code: "ALLOW_TRANSITIVE_SHARD_BRIDGE_PATH",
        effective_label: last_label.unwrap_or(effective_label),
    }
}

/// Node Number(x ?? 0): missing/null -> 0.
fn js_num(v: Option<&Json>) -> f64 {
    match v {
        None | Some(Json::Null) => 0.0,
        Some(Json::Num(n)) => *n,
        Some(Json::Bool(b)) => {
            if *b {
                1.0
            } else {
                0.0
            }
        }
        Some(Json::Str(s)) => {
            let t = s.trim();
            if t.is_empty() {
                0.0
            } else {
                t.parse::<f64>().unwrap_or(f64::NAN)
            }
        }
        _ => f64::NAN,
    }
}

fn js_bool(v: Option<&Json>) -> bool {
    v.map(|x| x.truthy()).unwrap_or(false)
}

fn parse_hop(o: &Json) -> BridgeHop {
    if matches!(o, Json::Null) {
        return BridgeHop::empty();
    }
    BridgeHop {
        source_shard_id: js_num(o.get("sourceShardId")),
        dest_shard_id: js_num(o.get("destShardId")),
        origin_epoch: js_num(o.get("originEpoch")),
        issued_at_epoch: js_num(o.get("issuedAtEpoch")),
        source_anchor_epoch: js_num(o.get("sourceAnchorEpoch")),
        dest_anchor_epoch: js_num(o.get("destAnchorEpoch")),
        source_anchor_hash: js_num(o.get("sourceAnchorHash")),
        dest_anchor_hash: js_num(o.get("destAnchorHash")),
        provenance_digest: js_num(o.get("provenanceDigest")),
        inbound_digest: js_num(o.get("inboundDigest")),
        signer_id: js_num(o.get("signerId")),
        signer_retired: js_bool(o.get("signerRetired")),
        signer_retired_at_epoch: js_num(o.get("signerRetiredAtEpoch")),
        signer_slashed: js_bool(o.get("signerSlashed")),
        receipt_verified: js_bool(o.get("receiptVerified")),
        non_equivocation: js_bool(o.get("nonEquivocation")),
        label_consistent: js_bool(o.get("labelConsistent")),
        quorum_signatures: js_num(o.get("quorumSignatures")),
        quorum_threshold: js_num(o.get("quorumThreshold")),
        roster_size: js_num(o.get("rosterSize")),
    }
}

fn parse_hops(v: Option<&Json>) -> Vec<BridgeHop> {
    match v {
        Some(Json::Arr(a)) => a.iter().map(parse_hop).collect(),
        _ => Vec::new(),
    }
}

fn parse_seal(v: Option<&Json>) -> PathSeal {
    PathSeal {
        path_seal_epoch: js_num(v.and_then(|x| x.get("pathSealEpoch"))),
        sealed_path_digest: js_num(v.and_then(|x| x.get("sealedPathDigest"))),
        sealed_shard_count: js_num(v.and_then(|x| x.get("sealedShardCount"))),
        sealed_floors: match v.and_then(|x| x.get("sealedFloors")) {
            Some(Json::Arr(a)) => Some(a.iter().map(|x| js_num(Some(x))).collect()),
            _ => None,
        },
    }
}

/// Merge base and shard view objects like JS spread of base, view, and minUnbondingFloor.
fn merge_shard(base: Option<&Json>, shard: Option<&Json>) -> Json {
    let mut kv: Vec<(String, Json)> = match base {
        Some(Json::Obj(b)) => b.clone(),
        _ => Vec::new(),
    };
    fn set(kv: &mut Vec<(String, Json)>, k: &str, v: Json) {
        if let Some(slot) = kv.iter_mut().find(|(kk, _)| kk == k) {
            slot.1 = v;
        } else {
            kv.push((k.to_string(), v));
        }
    }
    if let Some(Json::Obj(view)) = shard.and_then(|s| s.get("view")) {
        for (k, v) in view {
            set(&mut kv, k, v.clone());
        }
    }
    let floor = match shard.and_then(|s| s.get("unbondingFloor")) {
        None | Some(Json::Null) => Json::Num(0.0),
        Some(f) => f.clone(),
    };
    set(&mut kv, "minUnbondingFloor", floor);
    Json::Obj(kv)
}

fn parse_shard(base: Option<&Json>, shard: &Json) -> PathShard {
    let merged = merge_shard(base, Some(shard));
    let cert = merged.get("advanceCertA");
    PathShard {
        shard_id: js_num(shard.get("shardId")),
        unbonding_floor: js_num(shard.get("unbondingFloor")),
        cert_new_checkpoint_epoch: js_num(cert.and_then(|c| c.get("newCheckpointEpoch"))),
        cert_certified_at_epoch: js_num(cert.and_then(|c| c.get("certifiedAtEpoch"))),
        cert_compacted_anchor_hash: js_num(cert.and_then(|c| c.get("compactedAnchorHash"))),
        local: ca_request_from_json(&merged),
    }
}

fn parse_shards(base: Option<&Json>, v: Option<&Json>) -> Vec<PathShard> {
    match v {
        Some(Json::Arr(a)) => a.iter().map(|s| parse_shard(base, s)).collect(),
        _ => Vec::new(),
    }
}

fn present(v: Option<&Json>) -> bool {
    !matches!(v, None | Some(Json::Null))
}

pub fn request_from_json(v: &Json) -> TransitiveShardBridgeRequest {
    let null = Json::Null;
    let base = v.get("base").unwrap_or(&null);
    let base_entries_empty = base
        .get("entries")
        .and_then(|x| x.as_arr())
        .map(|a| a.is_empty())
        .unwrap_or(true);
    let base_relay_hop_count = js_num(base.get("relayHopCount"));
    let base_max_relay_hops = match base.get("maxRelayHops") {
        None | Some(Json::Null) => 6.0,
        other => js_num(other),
    };
    let current_epoch = match v.get("currentEpoch") {
        None | Some(Json::Null) => js_num(base.get("currentEpoch")),
        other => js_num(other),
    };
    let shards = parse_shards(Some(base), v.get("shards"));
    let shards_b = if present(v.get("shardsB")) {
        parse_shards(Some(base), v.get("shardsB"))
    } else {
        parse_shards(Some(base), v.get("shards"))
    };
    let hops = parse_hops(v.get("hops"));
    let hops_b = if present(v.get("hopsB")) {
        parse_hops(v.get("hopsB"))
    } else {
        hops.clone()
    };
    let seal = parse_seal(v.get("pathSeal"));
    let seal_b = if present(v.get("pathSealB")) {
        parse_seal(v.get("pathSealB"))
    } else {
        seal.clone()
    };
    TransitiveShardBridgeRequest {
        base_entries_empty,
        base_relay_hop_count,
        base_max_relay_hops,
        base_probe: crate::equivocation_quorum_clock::request_from_json(base),
        current_epoch,
        shards,
        shards_b,
        hops,
        hops_b,
        seal,
        seal_b,
    }
}
