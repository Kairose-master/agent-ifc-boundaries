//! AC-15 / H-44 Weak-Subjectivity Checkpoint Horizons & Long-Range
//! Posterior-Corruption Bounds for Stale Light-Client Anchors (T15.1-T15.3, AML-015).
//!
//! Single-semantics implementation matching Lean 4 (lean/AC/WeakSubjectivity.lean,
//! T15.1-T15.3) and Node.js agent-message-lab/enforcement/weak-subjectivity.mjs.
//! Strictly memory-safe (#![forbid(unsafe_code)]) with zero external deps.

use crate::chained_handoff_light_client::{
    allow_chained_handoff_light_client, chained_handoff_light_client_policy_from_preset,
    request_from_json as lc_request_from_json, revoked_digest, ChainedHandoffLightClientRequest,
    HandoffLink,
};
use crate::equivocation_quorum_clock::{
    allow_equivocation_quorum_clock, equivocation_quorum_clock_policy_from_preset,
    EquivocationQuorumClockRequest,
};
use crate::json::Json;
use crate::{Level, Policy};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointAnchor {
    pub epoch: u64,
    pub roster_digest: String,
    pub roster_size: usize,
    pub f: u64,
    pub revoked: Vec<String>,
    pub source_trusted: bool,
    pub invalidated: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeakSubjectivityPolicy {
    pub enforce_label_join: bool,
    pub enforce_chain_authorization: bool,
    pub enforce_joint_consistency: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

impl WeakSubjectivityPolicy {
    pub const FULL: Self = Self {
        enforce_label_join: true,
        enforce_chain_authorization: true,
        enforce_joint_consistency: true,
        enforce_dispersion_lease: true,
        enforce_seq_epoch_freshness: true,
    };
}

pub fn weak_subjectivity_policy_from_preset(p: &Policy) -> WeakSubjectivityPolicy {
    WeakSubjectivityPolicy {
        enforce_label_join: p.label_join,
        enforce_chain_authorization: p.owner_approval,
        enforce_joint_consistency: p.sender_metadata,
        enforce_dispersion_lease: p.cumulative_ledger,
        enforce_seq_epoch_freshness: p.latest_epoch,
    }
}

#[derive(Clone, Debug)]
pub struct WeakSubjectivityRequest {
    pub inner: EquivocationQuorumClockRequest,
    pub current_epoch: u64,
    pub max_checkpoint_age: u64,
    pub unbonding_horizon: u64,
    pub checkpoint_a: CheckpointAnchor,
    pub checkpoint_b: CheckpointAnchor,
    pub target_epoch: u64,
    pub target_roster: Vec<String>,
    pub target_f: u64,
    pub chain_a: Vec<HandoffLink>,
    pub chain_b: Vec<HandoffLink>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeakSubjectivityDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn checkpoint_age(current_epoch: u64, checkpoint_epoch: u64) -> u64 {
    current_epoch.saturating_sub(checkpoint_epoch)
}

pub fn retired_key_corruptible(
    current_epoch: u64,
    checkpoint_epoch: u64,
    unbonding_horizon: u64,
) -> bool {
    current_epoch >= checkpoint_epoch && (current_epoch - checkpoint_epoch) > unbonding_horizon
}

pub fn unbonding_bound_ok(max_checkpoint_age: u64, unbonding_horizon: u64) -> bool {
    max_checkpoint_age > 0 && unbonding_horizon > 0 && max_checkpoint_age <= unbonding_horizon
}

pub fn checkpoint_trust_ok(cp: &CheckpointAnchor) -> bool {
    cp.source_trusted && !cp.invalidated
}

pub fn checkpoint_horizon_ok(
    current_epoch: u64,
    checkpoint_epoch: u64,
    target_epoch: u64,
    max_checkpoint_age: u64,
) -> bool {
    max_checkpoint_age > 0
        && checkpoint_epoch <= current_epoch
        && (current_epoch - checkpoint_epoch) <= max_checkpoint_age
        && checkpoint_epoch <= target_epoch
        && target_epoch <= current_epoch
}

pub fn checkpoints_consistent(a: &CheckpointAnchor, b: &CheckpointAnchor) -> bool {
    a.epoch == b.epoch
        && a.roster_digest == b.roster_digest
        && a.roster_size == b.roster_size
        && a.f == b.f
        && revoked_digest(&a.revoked) == revoked_digest(&b.revoked)
}

pub fn allow_weak_subjectivity(
    req: &WeakSubjectivityRequest,
    policy: &WeakSubjectivityPolicy,
) -> WeakSubjectivityDecision {
    let synth_policy = Policy {
        id: "AC-15",
        gate_enabled: true,
        label_join: policy.enforce_label_join,
        owner_approval: policy.enforce_chain_authorization,
        sender_metadata: policy.enforce_joint_consistency,
        cumulative_ledger: policy.enforce_dispersion_lease,
        latest_epoch: policy.enforce_seq_epoch_freshness,
    };
    let inner_policy = equivocation_quorum_clock_policy_from_preset(&synth_policy);
    let lc_policy = chained_handoff_light_client_policy_from_preset(&synth_policy);

    let probe = allow_equivocation_quorum_clock(&req.inner, &inner_policy);
    let effective_label = probe.effective_label;
    let deny = |code: &'static str| WeakSubjectivityDecision {
        allow: false,
        code,
        effective_label,
    };

    if req.inner.entries.is_empty() {
        return deny("EMPTY_PROVENANCE_DIGEST");
    }
    if req.inner.relay_hop_count > req.inner.max_relay_hops {
        return deny("RELAY_HOP_LIMIT_EXCEEDED");
    }

    if policy.enforce_chain_authorization {
        if !req.checkpoint_a.source_trusted || !req.checkpoint_b.source_trusted {
            return deny("UNTRUSTED_CHECKPOINT_SOURCE");
        }
        if req.checkpoint_a.invalidated || req.checkpoint_b.invalidated {
            return deny("CHECKPOINT_INVALIDATED");
        }
    }

    if policy.enforce_dispersion_lease
        && !unbonding_bound_ok(req.max_checkpoint_age, req.unbonding_horizon)
    {
        return deny("HORIZON_EXCEEDS_UNBONDING_WINDOW");
    }

    if policy.enforce_seq_epoch_freshness {
        if req.checkpoint_a.epoch > req.current_epoch || req.checkpoint_b.epoch > req.current_epoch
        {
            return deny("FUTURE_CHECKPOINT_EPOCH");
        }
        if req.max_checkpoint_age == 0
            || (req.current_epoch - req.checkpoint_a.epoch) > req.max_checkpoint_age
            || (req.current_epoch - req.checkpoint_b.epoch) > req.max_checkpoint_age
        {
            return deny("CHECKPOINT_HORIZON_EXCEEDED");
        }
        if req.target_epoch < req.checkpoint_a.epoch
            || req.target_epoch < req.checkpoint_b.epoch
            || req.target_epoch > req.current_epoch
        {
            return deny("TARGET_EPOCH_OUT_OF_HORIZON");
        }
    }

    if policy.enforce_joint_consistency
        && !checkpoints_consistent(&req.checkpoint_a, &req.checkpoint_b)
    {
        return deny("CROSS_VERIFIER_CHECKPOINT_DIVERGENCE");
    }

    let lc_req = ChainedHandoffLightClientRequest {
        inner: req.inner.clone(),
        anchor_epoch: req.checkpoint_a.epoch,
        anchor_roster_digest: req.checkpoint_a.roster_digest.clone(),
        anchor_roster_size: req.checkpoint_a.roster_size,
        anchor_f: req.checkpoint_a.f,
        anchor_revoked: req.checkpoint_a.revoked.clone(),
        target_epoch: req.target_epoch,
        target_roster: req.target_roster.clone(),
        target_f: req.target_f,
        chain_a: req.chain_a.clone(),
        chain_b: req.chain_b.clone(),
    };

    let lc_res = allow_chained_handoff_light_client(&lc_req, &lc_policy);
    if lc_res.allow {
        WeakSubjectivityDecision {
            allow: true,
            code: "ALLOW_WEAK_SUBJECTIVITY_CHAINED_DIGEST",
            effective_label: lc_res.effective_label,
        }
    } else {
        WeakSubjectivityDecision {
            allow: false,
            code: lc_res.code,
            effective_label: lc_res.effective_label,
        }
    }
}

fn json_u64(v: Option<&Json>, default: u64) -> u64 {
    match v {
        Some(Json::Num(n)) if *n >= 0.0 => *n as u64,
        _ => default,
    }
}

fn json_str_vec(v: Option<&Json>) -> Vec<String> {
    match v {
        Some(Json::Arr(items)) => items
            .iter()
            .map(|x| match x {
                Json::Str(s) => s.clone(),
                Json::Num(n) => format!("{}", *n as i64),
                _ => String::new(),
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn checkpoint_from_json(v: Option<&Json>) -> CheckpointAnchor {
    let obj = match v {
        Some(j) => j,
        None => {
            return CheckpointAnchor {
                epoch: 0,
                roster_digest: String::new(),
                roster_size: 0,
                f: 0,
                revoked: Vec::new(),
                source_trusted: true,
                invalidated: false,
            }
        }
    };
    CheckpointAnchor {
        epoch: json_u64(obj.get("epoch"), 0),
        roster_digest: obj
            .get("rosterDigest")
            .and_then(|x| x.as_str())
            .unwrap_or("")
            .to_string(),
        roster_size: json_u64(obj.get("rosterSize"), 0) as usize,
        f: json_u64(obj.get("f"), 0),
        revoked: json_str_vec(obj.get("revoked")),
        source_trusted: obj
            .get("sourceTrusted")
            .and_then(|x| x.as_bool())
            .unwrap_or(true),
        invalidated: obj
            .get("invalidated")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
    }
}

pub fn request_from_json(v: &Json) -> WeakSubjectivityRequest {
    let lc = lc_request_from_json(v);
    WeakSubjectivityRequest {
        inner: lc.inner,
        current_epoch: json_u64(v.get("currentEpoch"), 0),
        max_checkpoint_age: json_u64(v.get("maxCheckpointAge"), 0),
        unbonding_horizon: json_u64(v.get("unbondingHorizon"), 0),
        checkpoint_a: checkpoint_from_json(v.get("checkpointA")),
        checkpoint_b: checkpoint_from_json(v.get("checkpointB")),
        target_epoch: lc.target_epoch,
        target_roster: lc.target_roster,
        target_f: lc.target_f,
        chain_a: lc.chain_a,
        chain_b: lc.chain_b,
    }
}
