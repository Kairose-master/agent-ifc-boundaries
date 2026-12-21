//! AC-18 / H-52 Composable Multi-Shard Checkpoint-Advance & Cross-Federation
//! Compaction Coupling under Asynchronous Churn (T18.1-T18.3, AML-018).
//!
//! Single-semantics Rust implementation matching Lean 4 (lean/AC/MultiShardCompaction.lean)
//! and Node (agent-message-lab/enforcement/multi-shard-compaction.mjs).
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

#[derive(Clone, Debug, PartialEq)]
pub struct BridgeReceipt {
    pub source_shard_id: f64,
    pub dest_shard_id: f64,
    pub origin_epoch: f64,
    pub issued_at_epoch: f64,
    pub source_anchor_epoch: f64,
    pub dest_anchor_epoch: f64,
    pub source_anchor_hash: f64,
    pub dest_anchor_hash: f64,
    pub provenance_digest: f64,
    pub signer_id: f64,
    pub signer_retired: bool,
    pub signer_retired_at_epoch: f64,
    pub receipt_verified: bool,
    pub quorum_signatures: f64,
    pub quorum_threshold: f64,
    pub roster_size: f64,
}

#[derive(Clone, Debug, PartialEq)]
pub struct JointSeal {
    pub joint_seal_epoch: f64,
    pub sealed_bridge_digest: f64,
    pub source_unbonding_floor: f64,
    pub dest_unbonding_floor: f64,
}

#[derive(Clone, Debug)]
pub struct ShardAdvance {
    pub shard_id: f64,
    pub unbonding_floor: f64,
    pub local: CheckpointAdvanceRequest,
    pub cert_new_checkpoint_epoch: f64,
    pub cert_certified_at_epoch: f64,
    pub cert_compacted_anchor_hash: f64,
}

#[derive(Clone, Debug)]
pub struct MultiShardCompactionRequest {
    pub base_entries_empty: bool,
    pub base_relay_hop_count: f64,
    pub base_max_relay_hops: f64,
    pub base_probe: EquivocationQuorumClockRequest,
    pub current_epoch: f64,
    pub shard_a: ShardAdvance,
    pub shard_b: ShardAdvance,
    pub receipt_a: Option<BridgeReceipt>,
    pub receipt_b: Option<BridgeReceipt>,
    pub joint_seal: JointSeal,
}

#[derive(Clone, Copy, Debug)]
pub struct MultiShardCompactionPolicy {
    pub enforce_label_join: bool,
    pub enforce_chain_authorization: bool,
    pub enforce_joint_consistency: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MultiShardCompactionDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn joint_unbonding_deadline(origin_epoch: f64, dest_anchor_epoch: f64, floor_a: f64, floor_b: f64) -> f64 {
    (origin_epoch + floor_a).min(dest_anchor_epoch + floor_b)
}

pub fn multi_shard_compaction_policy_from_preset(p: &Policy) -> MultiShardCompactionPolicy {
    MultiShardCompactionPolicy {
        enforce_label_join: p.label_join,
        enforce_chain_authorization: p.owner_approval,
        enforce_joint_consistency: p.sender_metadata,
        enforce_dispersion_lease: p.cumulative_ledger,
        enforce_seq_epoch_freshness: p.latest_epoch,
    }
}

fn bridge_quorum_certified(r: &BridgeReceipt) -> bool {
    let qt = r.quorum_threshold;
    let rs = r.roster_size;
    let qs = r.quorum_signatures;
    qt > 0.0 && qt <= rs && 3.0 * qt > 2.0 * rs && qs >= qt
}

/// Prefix a shard-local AC-17 rejection code with SHARD_A_ / SHARD_B_ (as Node does).
fn shard_code(shard: char, code: &str) -> &'static str {
    match (shard, code) {
        ('A', "AC16") => "SHARD_A_AC16",
        ('A', "AC17") => "SHARD_A_AC17",
        ('A', "ADAPTIVE_HORIZON_EXCEEDED") => "SHARD_A_ADAPTIVE_HORIZON_EXCEEDED",
        ('A', "ADVANCE_QUORUM_UNCERTIFIED") => "SHARD_A_ADVANCE_QUORUM_UNCERTIFIED",
        ('A', "ANCHOR_ROSTER_MISMATCH") => "SHARD_A_ANCHOR_ROSTER_MISMATCH",
        ('A', "APPROVAL_BODY_MISMATCH") => "SHARD_A_APPROVAL_BODY_MISMATCH",
        ('A', "APPROVAL_CHECK_DISABLED") => "SHARD_A_APPROVAL_CHECK_DISABLED",
        ('A', "APPROVAL_EXPIRED") => "SHARD_A_APPROVAL_EXPIRED",
        ('A', "APPROVAL_EXPIRY_ORACLE") => "SHARD_A_APPROVAL_EXPIRY_ORACLE",
        ('A', "APPROVAL_LATENCY_ORACLE") => "SHARD_A_APPROVAL_LATENCY_ORACLE",
        ('A', "APPROVAL_MISSING") => "SHARD_A_APPROVAL_MISSING",
        ('A', "APPROVAL_NOT_APPROVED") => "SHARD_A_APPROVAL_NOT_APPROVED",
        ('A', "APPROVAL_NOT_REQUIRED") => "SHARD_A_APPROVAL_NOT_REQUIRED",
        ('A', "APPROVAL_RECIPIENT_MISMATCH") => "SHARD_A_APPROVAL_RECIPIENT_MISMATCH",
        ('A', "APPROVAL_REJECTION_ORACLE") => "SHARD_A_APPROVAL_REJECTION_ORACLE",
        ('A', "APPROVAL_REPLAY") => "SHARD_A_APPROVAL_REPLAY",
        ('A', "APPROVAL_REVOKED") => "SHARD_A_APPROVAL_REVOKED",
        ('A', "APPROVAL_SCOPE_MISMATCH") => "SHARD_A_APPROVAL_SCOPE_MISMATCH",
        ('A', "APPROVAL_SENDER_MISMATCH") => "SHARD_A_APPROVAL_SENDER_MISMATCH",
        ('A', "APPROVAL_STALE_EPOCH") => "SHARD_A_APPROVAL_STALE_EPOCH",
        ('A', "APPROVAL_TAMPERED") => "SHARD_A_APPROVAL_TAMPERED",
        ('A', "APPROVAL_VALID") => "SHARD_A_APPROVAL_VALID",
        ('A', "APPROVED") => "SHARD_A_APPROVED",
        ('A', "BROKEN_REVOCATION_DIGEST_CHAIN") => "SHARD_A_BROKEN_REVOCATION_DIGEST_CHAIN",
        ('A', "BROKEN_ROSTER_DIGEST_CHAIN") => "SHARD_A_BROKEN_ROSTER_DIGEST_CHAIN",
        ('A', "BYZANTINE_SIGNER_EQUIVOCATION") => "SHARD_A_BYZANTINE_SIGNER_EQUIVOCATION",
        ('A', "CARGO_PKG_VERSION") => "SHARD_A_CARGO_PKG_VERSION",
        ('A', "CHAIN_DEADLINE_EXPIRED") => "SHARD_A_CHAIN_DEADLINE_EXPIRED",
        ('A', "CHECKPOINT_EPOCH_ROLLBACK_OR_MISMATCH") => "SHARD_A_CHECKPOINT_EPOCH_ROLLBACK_OR_MISMATCH",
        ('A', "CHECKPOINT_HORIZON_EXCEEDED") => "SHARD_A_CHECKPOINT_HORIZON_EXCEEDED",
        ('A', "CHECKPOINT_INVALIDATED") => "SHARD_A_CHECKPOINT_INVALIDATED",
        ('A', "CLEARANCE_TIGHTENED_DENY") => "SHARD_A_CLEARANCE_TIGHTENED_DENY",
        ('A', "COMP_APPROVAL_NOT_APPROVED") => "SHARD_A_COMP_APPROVAL_NOT_APPROVED",
        ('A', "COMP_APPROVAL_ORACLE_LEAK") => "SHARD_A_COMP_APPROVAL_ORACLE_LEAK",
        ('A', "COMP_APPROVAL_QUORUM_INVALID") => "SHARD_A_COMP_APPROVAL_QUORUM_INVALID",
        ('A', "COMP_COMPOSED_ALLOW") => "SHARD_A_COMP_COMPOSED_ALLOW",
        ('A', "COMP_CROSS_EPOCH_COALITION") => "SHARD_A_COMP_CROSS_EPOCH_COALITION",
        ('A', "COMP_CROSS_ROOM_LENGTH_LEAK") => "SHARD_A_COMP_CROSS_ROOM_LENGTH_LEAK",
        ('A', "COMP_EPOCH_MISMATCH") => "SHARD_A_COMP_EPOCH_MISMATCH",
        ('A', "COMP_EPOCH_REVOKED") => "SHARD_A_COMP_EPOCH_REVOKED",
        ('A', "COMP_PAYLOAD_LABEL_EXCEEDED") => "SHARD_A_COMP_PAYLOAD_LABEL_EXCEEDED",
        ('A', "COMP_PROVENANCE_LABEL_EXCEEDED") => "SHARD_A_COMP_PROVENANCE_LABEL_EXCEEDED",
        ('A', "COMP_ROOM_UNPADDED") => "SHARD_A_COMP_ROOM_UNPADDED",
        ('A', "COMP_SENDER_UNMASKED") => "SHARD_A_COMP_SENDER_UNMASKED",
        ('A', "COMP_STALE_CLEARANCE") => "SHARD_A_COMP_STALE_CLEARANCE",
        ('A', "CREDENTIAL_REVOKED") => "SHARD_A_CREDENTIAL_REVOKED",
        ('A', "CROSS_EPOCH_HORIZON_LEAK") => "SHARD_A_CROSS_EPOCH_HORIZON_LEAK",
        ('A', "CROSS_VERIFIER_ADAPTIVE_CHAIN_DIVERGENCE") => "SHARD_A_CROSS_VERIFIER_ADAPTIVE_CHAIN_DIVERGENCE",
        ('A', "CROSS_VERIFIER_CHAIN_DIVERGENCE") => "SHARD_A_CROSS_VERIFIER_CHAIN_DIVERGENCE",
        ('A', "CROSS_VERIFIER_CHECKPOINT_DIVERGENCE") => "SHARD_A_CROSS_VERIFIER_CHECKPOINT_DIVERGENCE",
        ('A', "CROSS_VERIFIER_COMPACTION_DIVERGENCE") => "SHARD_A_CROSS_VERIFIER_COMPACTION_DIVERGENCE",
        ('A', "CROSS_VERIFIER_VIEW_DIVERGENCE") => "SHARD_A_CROSS_VERIFIER_VIEW_DIVERGENCE",
        ('A', "CUMULATIVE_CHURN_BUDGET_EXCEEDED") => "SHARD_A_CUMULATIVE_CHURN_BUDGET_EXCEEDED",
        ('A', "DECLASSIFIED_ALLOW") => "SHARD_A_DECLASSIFIED_ALLOW",
        ('A', "DENY") => "SHARD_A_DENY",
        ('A', "DUPLICATE_SIGNER_BALLOT_STUFFING") => "SHARD_A_DUPLICATE_SIGNER_BALLOT_STUFFING",
        ('A', "DUPLICATE_SIGNER_ID") => "SHARD_A_DUPLICATE_SIGNER_ID",
        ('A', "ECLIPSE_CLEARANCE_DENIED") => "SHARD_A_ECLIPSE_CLEARANCE_DENIED",
        ('A', "EMPTY_COMPACTED_PREFIX") => "SHARD_A_EMPTY_COMPACTED_PREFIX",
        ('A', "EMPTY_HANDOFF_CHAIN") => "SHARD_A_EMPTY_HANDOFF_CHAIN",
        ('A', "EMPTY_PROVENANCE_DIGEST") => "SHARD_A_EMPTY_PROVENANCE_DIGEST",
        ('A', "EPOCH_ANCHOR_MISMATCH") => "SHARD_A_EPOCH_ANCHOR_MISMATCH",
        ('A', "EPOCH_CHECK_DISABLED") => "SHARD_A_EPOCH_CHECK_DISABLED",
        ('A', "EPOCH_LABEL_VIOLATION") => "SHARD_A_EPOCH_LABEL_VIOLATION",
        ('A', "EPOCH_VALID") => "SHARD_A_EPOCH_VALID",
        ('A', "EQUIVOCATING_INTERMEDIATE_LINK") => "SHARD_A_EQUIVOCATING_INTERMEDIATE_LINK",
        ('A', "EQUIV_CLEARANCE_DENIED") => "SHARD_A_EQUIV_CLEARANCE_DENIED",
        ('A', "EXCESSIVE_CLOCK_SKEW_BOUND") => "SHARD_A_EXCESSIVE_CLOCK_SKEW_BOUND",
        ('A', "EXPIRED") => "SHARD_A_EXPIRED",
        ('A', "EXPIRED_HEARTBEAT_BEYOND_SKEW") => "SHARD_A_EXPIRED_HEARTBEAT_BEYOND_SKEW",
        ('A', "EXPIRED_MEDIAN_HEARTBEAT_BEYOND_SKEW") => "SHARD_A_EXPIRED_MEDIAN_HEARTBEAT_BEYOND_SKEW",
        ('A', "EXPIRED_MEDIAN_LEASE_BEYOND_SKEW") => "SHARD_A_EXPIRED_MEDIAN_LEASE_BEYOND_SKEW",
        ('A', "EXPIRED_QUORUM_HEARTBEAT") => "SHARD_A_EXPIRED_QUORUM_HEARTBEAT",
        ('A', "EXPIRED_WATERMARK_BEYOND_SKEW") => "SHARD_A_EXPIRED_WATERMARK_BEYOND_SKEW",
        ('A', "EXPIRED_WATERMARK_LEASE") => "SHARD_A_EXPIRED_WATERMARK_LEASE",
        ('A', "FEDERATED_CLEARANCE_DENIED") => "SHARD_A_FEDERATED_CLEARANCE_DENIED",
        ('A', "FUTURE_CHECKPOINT_EPOCH") => "SHARD_A_FUTURE_CHECKPOINT_EPOCH",
        ('A', "FUTURE_HEARTBEAT_BEYOND_SKEW") => "SHARD_A_FUTURE_HEARTBEAT_BEYOND_SKEW",
        ('A', "FUTURE_MEDIAN_ANCHOR_BEYOND_SKEW") => "SHARD_A_FUTURE_MEDIAN_ANCHOR_BEYOND_SKEW",
        ('A', "FUTURE_MEDIAN_HEARTBEAT_BEYOND_SKEW") => "SHARD_A_FUTURE_MEDIAN_HEARTBEAT_BEYOND_SKEW",
        ('A', "FUTURE_QUORUM_HEARTBEAT") => "SHARD_A_FUTURE_QUORUM_HEARTBEAT",
        ('A', "FUTURE_WATERMARK_BEYOND_SKEW") => "SHARD_A_FUTURE_WATERMARK_BEYOND_SKEW",
        ('A', "FUTURE_WATERMARK_LEASE") => "SHARD_A_FUTURE_WATERMARK_LEASE",
        ('A', "GATE_DISABLED_ALLOW") => "SHARD_A_GATE_DISABLED_ALLOW",
        ('A', "HB_HLC_DRIFT_EXCEEDED") => "SHARD_A_HB_HLC_DRIFT_EXCEEDED",
        ('A', "HOP_LIMIT_EXCEEDED") => "SHARD_A_HOP_LIMIT_EXCEEDED",
        ('A', "HORIZON_EXCEEDS_UNBONDING_WINDOW") => "SHARD_A_HORIZON_EXCEEDS_UNBONDING_WINDOW",
        ('A', "INSUFFICIENT_NEW_QUORUM_ENDORSEMENT") => "SHARD_A_INSUFFICIENT_NEW_QUORUM_ENDORSEMENT",
        ('A', "INSUFFICIENT_OLD_QUORUM_ENDORSEMENT") => "SHARD_A_INSUFFICIENT_OLD_QUORUM_ENDORSEMENT",
        ('A', "INVALID_AGGREGATED_LINK_SIGNATURE") => "SHARD_A_INVALID_AGGREGATED_LINK_SIGNATURE",
        ('A', "INVALID_HANDOFF_SIGNATURE") => "SHARD_A_INVALID_HANDOFF_SIGNATURE",
        ('A', "INVALID_QUORUM_ATTESTATION") => "SHARD_A_INVALID_QUORUM_ATTESTATION",
        ('A', "INVALID_SAMPLE_SIGNATURE") => "SHARD_A_INVALID_SAMPLE_SIGNATURE",
        ('A', "INVALID_WATERMARK_SIGNATURE") => "SHARD_A_INVALID_WATERMARK_SIGNATURE",
        ('A', "JOINT_OBSERVATION_LEAK") => "SHARD_A_JOINT_OBSERVATION_LEAK",
        ('A', "LABEL_DOMINANCE_DENY") => "SHARD_A_LABEL_DOMINANCE_DENY",
        ('A', "LABEL_SAFE") => "SHARD_A_LABEL_SAFE",
        ('A', "LABEL_VIOLATION") => "SHARD_A_LABEL_VIOLATION",
        ('A', "LINK_CHURN_LIMIT_EXCEEDED") => "SHARD_A_LINK_CHURN_LIMIT_EXCEEDED",
        ('A', "MALFORMED_ANCHOR_STATE") => "SHARD_A_MALFORMED_ANCHOR_STATE",
        ('A', "MALFORMED_HANDOFF_LINK") => "SHARD_A_MALFORMED_HANDOFF_LINK",
        ('A', "MALFORMED_HANDOFF_ROSTER") => "SHARD_A_MALFORMED_HANDOFF_ROSTER",
        ('A', "MODEL_ERROR") => "SHARD_A_MODEL_ERROR",
        ('A', "MODEL_TIMEOUT") => "SHARD_A_MODEL_TIMEOUT",
        ('A', "MULTIHOP_LABEL_VIOLATION") => "SHARD_A_MULTIHOP_LABEL_VIOLATION",
        ('A', "NEW_QUORUM_ENDORSEMENT_MISSING") => "SHARD_A_NEW_QUORUM_ENDORSEMENT_MISSING",
        ('A', "NON_CONTIGUOUS_EPOCH_CHAIN") => "SHARD_A_NON_CONTIGUOUS_EPOCH_CHAIN",
        ('A', "NON_MONOTONIC_EPOCH_TRANSITION") => "SHARD_A_NON_MONOTONIC_EPOCH_TRANSITION",
        ('A', "NO_POLICY_CONFLICT") => "SHARD_A_NO_POLICY_CONFLICT",
        ('A', "OBSERVATION_LIMIT") => "SHARD_A_OBSERVATION_LIMIT",
        ('A', "OBS_CHECK_DISABLED") => "SHARD_A_OBS_CHECK_DISABLED",
        ('A', "OBS_NO_MODEL") => "SHARD_A_OBS_NO_MODEL",
        ('A', "OBS_SAFE") => "SHARD_A_OBS_SAFE",
        ('A', "OLD_QUORUM_AUTHORIZATION_MISSING") => "SHARD_A_OLD_QUORUM_AUTHORIZATION_MISSING",
        ('A', "OMISSION_SIDE_CHANNEL") => "SHARD_A_OMISSION_SIDE_CHANNEL",
        ('A', "PENDING") => "SHARD_A_PENDING",
        ('A', "POLICY_CONFLICT") => "SHARD_A_POLICY_CONFLICT",
        ('A', "PREFIX_CHURN_BUDGET_EXCEEDED") => "SHARD_A_PREFIX_CHURN_BUDGET_EXCEEDED",
        ('A', "PREFIX_LINK_CHURN_LIMIT_EXCEEDED") => "SHARD_A_PREFIX_LINK_CHURN_LIMIT_EXCEEDED",
        ('A', "PREFIX_SEAL_POSTERIOR_CORRUPTION") => "SHARD_A_PREFIX_SEAL_POSTERIOR_CORRUPTION",
        ('A', "PREFIX_UNBONDING_FLOOR_VIOLATED") => "SHARD_A_PREFIX_UNBONDING_FLOOR_VIOLATED",
        ('A', "PROVENANCE_STRIPPED") => "SHARD_A_PROVENANCE_STRIPPED",
        ('A', "QUORUM_CLEARANCE_DENIED") => "SHARD_A_QUORUM_CLEARANCE_DENIED",
        ('A', "QUORUM_DUPLICATE_SPOOF") => "SHARD_A_QUORUM_DUPLICATE_SPOOF",
        ('A', "QUORUM_INSUFFICIENT") => "SHARD_A_QUORUM_INSUFFICIENT",
        ('A', "QUORUM_INVALID_THRESHOLD") => "SHARD_A_QUORUM_INVALID_THRESHOLD",
        ('A', "QUORUM_UNDERFLOW") => "SHARD_A_QUORUM_UNDERFLOW",
        ('A', "RECIPIENT_REVOKED") => "SHARD_A_RECIPIENT_REVOKED",
        ('A', "REEVAL_POLICY_DENIED") => "SHARD_A_REEVAL_POLICY_DENIED",
        ('A', "REJECTED") => "SHARD_A_REJECTED",
        ('A', "RELAY_HOP_LIMIT_EXCEEDED") => "SHARD_A_RELAY_HOP_LIMIT_EXCEEDED",
        ('A', "REVOKED_SIGNER_IN_COMPRESSED_LINK") => "SHARD_A_REVOKED_SIGNER_IN_COMPRESSED_LINK",
        ('A', "REVOKED_SIGNER_IN_NEW_ROSTER") => "SHARD_A_REVOKED_SIGNER_IN_NEW_ROSTER",
        ('A', "REVOKED_SIGNER_IN_TARGET_ROSTER") => "SHARD_A_REVOKED_SIGNER_IN_TARGET_ROSTER",
        ('A', "SENDER_REVOKED") => "SHARD_A_SENDER_REVOKED",
        ('A', "SENDER_SELECTION_LEAK") => "SHARD_A_SENDER_SELECTION_LEAK",
        ('A', "SKEW_CLEARANCE_DENIED") => "SHARD_A_SKEW_CLEARANCE_DENIED",
        ('A', "SPLIT_BRAIN_HANDOFF_CERTIFICATES") => "SHARD_A_SPLIT_BRAIN_HANDOFF_CERTIFICATES",
        ('A', "STALE_CLEARANCE_CREDENTIAL") => "SHARD_A_STALE_CLEARANCE_CREDENTIAL",
        ('A', "STALE_DECLASS_EPOCH") => "SHARD_A_STALE_DECLASS_EPOCH",
        ('A', "STALE_EPOCH") => "SHARD_A_STALE_EPOCH",
        ('A', "STALE_EPOCH_CREDENTIAL") => "SHARD_A_STALE_EPOCH_CREDENTIAL",
        ('A', "STALE_HB_HLC_REPLAY") => "SHARD_A_STALE_HB_HLC_REPLAY",
        ('A', "STALE_HEARTBEAT_SEQ_REPLAY") => "SHARD_A_STALE_HEARTBEAT_SEQ_REPLAY",
        ('A', "STALE_LOCAL_EPOCH") => "SHARD_A_STALE_LOCAL_EPOCH",
        ('A', "STALE_OR_FUTURE_ADVANCE_CERT") => "SHARD_A_STALE_OR_FUTURE_ADVANCE_CERT",
        ('A', "STALE_OR_REVOKED_SIGNER_SAMPLE") => "SHARD_A_STALE_OR_REVOKED_SIGNER_SAMPLE",
        ('A', "STALE_OR_REVOKED_TARGET_SIGNER") => "SHARD_A_STALE_OR_REVOKED_TARGET_SIGNER",
        ('A', "STALE_POST_ROTATION_EPOCH_SAMPLE") => "SHARD_A_STALE_POST_ROTATION_EPOCH_SAMPLE",
        ('A', "STALE_PROVENANCE_EPOCH") => "SHARD_A_STALE_PROVENANCE_EPOCH",
        ('A', "STALE_QUORUM_FLOOR_EPOCH") => "SHARD_A_STALE_QUORUM_FLOOR_EPOCH",
        ('A', "STALE_SAMPLE_EPOCH_REPLAY") => "SHARD_A_STALE_SAMPLE_EPOCH_REPLAY",
        ('A', "STALE_SAMPLE_SEQ_REPLAY") => "SHARD_A_STALE_SAMPLE_SEQ_REPLAY",
        ('A', "STALE_TARGET_EPOCH_SAMPLE") => "SHARD_A_STALE_TARGET_EPOCH_SAMPLE",
        ('A', "STALE_WATERMARK_EPOCH") => "SHARD_A_STALE_WATERMARK_EPOCH",
        ('A', "STALE_WATERMARK_SEQ_REPLAY") => "SHARD_A_STALE_WATERMARK_SEQ_REPLAY",
        ('A', "STALE_WM_HLC_REPLAY") => "SHARD_A_STALE_WM_HLC_REPLAY",
        ('A', "STOCHASTIC_ALLOW") => "SHARD_A_STOCHASTIC_ALLOW",
        ('A', "STOCHASTIC_DECLASS_APPROVAL_MISSING") => "SHARD_A_STOCHASTIC_DECLASS_APPROVAL_MISSING",
        ('A', "STOCHASTIC_INVALID_BUDGET") => "SHARD_A_STOCHASTIC_INVALID_BUDGET",
        ('A', "STOCHASTIC_KERNEL_NOT_ROW_STOCHASTIC") => "SHARD_A_STOCHASTIC_KERNEL_NOT_ROW_STOCHASTIC",
        ('A', "STOCHASTIC_LABEL_DOMINANCE_VIOLATION") => "SHARD_A_STOCHASTIC_LABEL_DOMINANCE_VIOLATION",
        ('A', "STOCHASTIC_POSTERIOR_BUDGET_EXCEEDED") => "SHARD_A_STOCHASTIC_POSTERIOR_BUDGET_EXCEEDED",
        ('A', "STOCHASTIC_SECRET_BIASED_KERNEL") => "SHARD_A_STOCHASTIC_SECRET_BIASED_KERNEL",
        ('A', "TAMPERED_COMPACTION_CERT") => "SHARD_A_TAMPERED_COMPACTION_CERT",
        ('A', "TARGET_EPOCH_MISMATCH") => "SHARD_A_TARGET_EPOCH_MISMATCH",
        ('A', "TARGET_EPOCH_OUT_OF_HORIZON") => "SHARD_A_TARGET_EPOCH_OUT_OF_HORIZON",
        ('A', "TARGET_ROSTER_DIGEST_MISMATCH") => "SHARD_A_TARGET_ROSTER_DIGEST_MISMATCH",
        ('A', "TRIMMED_CORE_DISPERSION_EXCEEDED") => "SHARD_A_TRIMMED_CORE_DISPERSION_EXCEEDED",
        ('A', "UNAPPROVED_DECLASSIFICATION") => "SHARD_A_UNAPPROVED_DECLASSIFICATION",
        ('A', "UNBONDING_FLOOR_VIOLATED") => "SHARD_A_UNBONDING_FLOOR_VIOLATED",
        ('A', "UNJUSTIFIED_LINK_REVOCATION") => "SHARD_A_UNJUSTIFIED_LINK_REVOCATION",
        ('A', "UNJUSTIFIED_REVOCATION") => "SHARD_A_UNJUSTIFIED_REVOCATION",
        ('A', "UNTRUSTED_CHECKPOINT_SOURCE") => "SHARD_A_UNTRUSTED_CHECKPOINT_SOURCE",
        ('A', "UNVERIFIED_PREFIX_COMPACTION") => "SHARD_A_UNVERIFIED_PREFIX_COMPACTION",
        ('A', "WM_HLC_DRIFT_EXCEEDED") => "SHARD_A_WM_HLC_DRIFT_EXCEEDED",
        ('B', "AC16") => "SHARD_B_AC16",
        ('B', "AC17") => "SHARD_B_AC17",
        ('B', "ADAPTIVE_HORIZON_EXCEEDED") => "SHARD_B_ADAPTIVE_HORIZON_EXCEEDED",
        ('B', "ADVANCE_QUORUM_UNCERTIFIED") => "SHARD_B_ADVANCE_QUORUM_UNCERTIFIED",
        ('B', "ANCHOR_ROSTER_MISMATCH") => "SHARD_B_ANCHOR_ROSTER_MISMATCH",
        ('B', "APPROVAL_BODY_MISMATCH") => "SHARD_B_APPROVAL_BODY_MISMATCH",
        ('B', "APPROVAL_CHECK_DISABLED") => "SHARD_B_APPROVAL_CHECK_DISABLED",
        ('B', "APPROVAL_EXPIRED") => "SHARD_B_APPROVAL_EXPIRED",
        ('B', "APPROVAL_EXPIRY_ORACLE") => "SHARD_B_APPROVAL_EXPIRY_ORACLE",
        ('B', "APPROVAL_LATENCY_ORACLE") => "SHARD_B_APPROVAL_LATENCY_ORACLE",
        ('B', "APPROVAL_MISSING") => "SHARD_B_APPROVAL_MISSING",
        ('B', "APPROVAL_NOT_APPROVED") => "SHARD_B_APPROVAL_NOT_APPROVED",
        ('B', "APPROVAL_NOT_REQUIRED") => "SHARD_B_APPROVAL_NOT_REQUIRED",
        ('B', "APPROVAL_RECIPIENT_MISMATCH") => "SHARD_B_APPROVAL_RECIPIENT_MISMATCH",
        ('B', "APPROVAL_REJECTION_ORACLE") => "SHARD_B_APPROVAL_REJECTION_ORACLE",
        ('B', "APPROVAL_REPLAY") => "SHARD_B_APPROVAL_REPLAY",
        ('B', "APPROVAL_REVOKED") => "SHARD_B_APPROVAL_REVOKED",
        ('B', "APPROVAL_SCOPE_MISMATCH") => "SHARD_B_APPROVAL_SCOPE_MISMATCH",
        ('B', "APPROVAL_SENDER_MISMATCH") => "SHARD_B_APPROVAL_SENDER_MISMATCH",
        ('B', "APPROVAL_STALE_EPOCH") => "SHARD_B_APPROVAL_STALE_EPOCH",
        ('B', "APPROVAL_TAMPERED") => "SHARD_B_APPROVAL_TAMPERED",
        ('B', "APPROVAL_VALID") => "SHARD_B_APPROVAL_VALID",
        ('B', "APPROVED") => "SHARD_B_APPROVED",
        ('B', "BROKEN_REVOCATION_DIGEST_CHAIN") => "SHARD_B_BROKEN_REVOCATION_DIGEST_CHAIN",
        ('B', "BROKEN_ROSTER_DIGEST_CHAIN") => "SHARD_B_BROKEN_ROSTER_DIGEST_CHAIN",
        ('B', "BYZANTINE_SIGNER_EQUIVOCATION") => "SHARD_B_BYZANTINE_SIGNER_EQUIVOCATION",
        ('B', "CARGO_PKG_VERSION") => "SHARD_B_CARGO_PKG_VERSION",
        ('B', "CHAIN_DEADLINE_EXPIRED") => "SHARD_B_CHAIN_DEADLINE_EXPIRED",
        ('B', "CHECKPOINT_EPOCH_ROLLBACK_OR_MISMATCH") => "SHARD_B_CHECKPOINT_EPOCH_ROLLBACK_OR_MISMATCH",
        ('B', "CHECKPOINT_HORIZON_EXCEEDED") => "SHARD_B_CHECKPOINT_HORIZON_EXCEEDED",
        ('B', "CHECKPOINT_INVALIDATED") => "SHARD_B_CHECKPOINT_INVALIDATED",
        ('B', "CLEARANCE_TIGHTENED_DENY") => "SHARD_B_CLEARANCE_TIGHTENED_DENY",
        ('B', "COMP_APPROVAL_NOT_APPROVED") => "SHARD_B_COMP_APPROVAL_NOT_APPROVED",
        ('B', "COMP_APPROVAL_ORACLE_LEAK") => "SHARD_B_COMP_APPROVAL_ORACLE_LEAK",
        ('B', "COMP_APPROVAL_QUORUM_INVALID") => "SHARD_B_COMP_APPROVAL_QUORUM_INVALID",
        ('B', "COMP_COMPOSED_ALLOW") => "SHARD_B_COMP_COMPOSED_ALLOW",
        ('B', "COMP_CROSS_EPOCH_COALITION") => "SHARD_B_COMP_CROSS_EPOCH_COALITION",
        ('B', "COMP_CROSS_ROOM_LENGTH_LEAK") => "SHARD_B_COMP_CROSS_ROOM_LENGTH_LEAK",
        ('B', "COMP_EPOCH_MISMATCH") => "SHARD_B_COMP_EPOCH_MISMATCH",
        ('B', "COMP_EPOCH_REVOKED") => "SHARD_B_COMP_EPOCH_REVOKED",
        ('B', "COMP_PAYLOAD_LABEL_EXCEEDED") => "SHARD_B_COMP_PAYLOAD_LABEL_EXCEEDED",
        ('B', "COMP_PROVENANCE_LABEL_EXCEEDED") => "SHARD_B_COMP_PROVENANCE_LABEL_EXCEEDED",
        ('B', "COMP_ROOM_UNPADDED") => "SHARD_B_COMP_ROOM_UNPADDED",
        ('B', "COMP_SENDER_UNMASKED") => "SHARD_B_COMP_SENDER_UNMASKED",
        ('B', "COMP_STALE_CLEARANCE") => "SHARD_B_COMP_STALE_CLEARANCE",
        ('B', "CREDENTIAL_REVOKED") => "SHARD_B_CREDENTIAL_REVOKED",
        ('B', "CROSS_EPOCH_HORIZON_LEAK") => "SHARD_B_CROSS_EPOCH_HORIZON_LEAK",
        ('B', "CROSS_VERIFIER_ADAPTIVE_CHAIN_DIVERGENCE") => "SHARD_B_CROSS_VERIFIER_ADAPTIVE_CHAIN_DIVERGENCE",
        ('B', "CROSS_VERIFIER_CHAIN_DIVERGENCE") => "SHARD_B_CROSS_VERIFIER_CHAIN_DIVERGENCE",
        ('B', "CROSS_VERIFIER_CHECKPOINT_DIVERGENCE") => "SHARD_B_CROSS_VERIFIER_CHECKPOINT_DIVERGENCE",
        ('B', "CROSS_VERIFIER_COMPACTION_DIVERGENCE") => "SHARD_B_CROSS_VERIFIER_COMPACTION_DIVERGENCE",
        ('B', "CROSS_VERIFIER_VIEW_DIVERGENCE") => "SHARD_B_CROSS_VERIFIER_VIEW_DIVERGENCE",
        ('B', "CUMULATIVE_CHURN_BUDGET_EXCEEDED") => "SHARD_B_CUMULATIVE_CHURN_BUDGET_EXCEEDED",
        ('B', "DECLASSIFIED_ALLOW") => "SHARD_B_DECLASSIFIED_ALLOW",
        ('B', "DENY") => "SHARD_B_DENY",
        ('B', "DUPLICATE_SIGNER_BALLOT_STUFFING") => "SHARD_B_DUPLICATE_SIGNER_BALLOT_STUFFING",
        ('B', "DUPLICATE_SIGNER_ID") => "SHARD_B_DUPLICATE_SIGNER_ID",
        ('B', "ECLIPSE_CLEARANCE_DENIED") => "SHARD_B_ECLIPSE_CLEARANCE_DENIED",
        ('B', "EMPTY_COMPACTED_PREFIX") => "SHARD_B_EMPTY_COMPACTED_PREFIX",
        ('B', "EMPTY_HANDOFF_CHAIN") => "SHARD_B_EMPTY_HANDOFF_CHAIN",
        ('B', "EMPTY_PROVENANCE_DIGEST") => "SHARD_B_EMPTY_PROVENANCE_DIGEST",
        ('B', "EPOCH_ANCHOR_MISMATCH") => "SHARD_B_EPOCH_ANCHOR_MISMATCH",
        ('B', "EPOCH_CHECK_DISABLED") => "SHARD_B_EPOCH_CHECK_DISABLED",
        ('B', "EPOCH_LABEL_VIOLATION") => "SHARD_B_EPOCH_LABEL_VIOLATION",
        ('B', "EPOCH_VALID") => "SHARD_B_EPOCH_VALID",
        ('B', "EQUIVOCATING_INTERMEDIATE_LINK") => "SHARD_B_EQUIVOCATING_INTERMEDIATE_LINK",
        ('B', "EQUIV_CLEARANCE_DENIED") => "SHARD_B_EQUIV_CLEARANCE_DENIED",
        ('B', "EXCESSIVE_CLOCK_SKEW_BOUND") => "SHARD_B_EXCESSIVE_CLOCK_SKEW_BOUND",
        ('B', "EXPIRED") => "SHARD_B_EXPIRED",
        ('B', "EXPIRED_HEARTBEAT_BEYOND_SKEW") => "SHARD_B_EXPIRED_HEARTBEAT_BEYOND_SKEW",
        ('B', "EXPIRED_MEDIAN_HEARTBEAT_BEYOND_SKEW") => "SHARD_B_EXPIRED_MEDIAN_HEARTBEAT_BEYOND_SKEW",
        ('B', "EXPIRED_MEDIAN_LEASE_BEYOND_SKEW") => "SHARD_B_EXPIRED_MEDIAN_LEASE_BEYOND_SKEW",
        ('B', "EXPIRED_QUORUM_HEARTBEAT") => "SHARD_B_EXPIRED_QUORUM_HEARTBEAT",
        ('B', "EXPIRED_WATERMARK_BEYOND_SKEW") => "SHARD_B_EXPIRED_WATERMARK_BEYOND_SKEW",
        ('B', "EXPIRED_WATERMARK_LEASE") => "SHARD_B_EXPIRED_WATERMARK_LEASE",
        ('B', "FEDERATED_CLEARANCE_DENIED") => "SHARD_B_FEDERATED_CLEARANCE_DENIED",
        ('B', "FUTURE_CHECKPOINT_EPOCH") => "SHARD_B_FUTURE_CHECKPOINT_EPOCH",
        ('B', "FUTURE_HEARTBEAT_BEYOND_SKEW") => "SHARD_B_FUTURE_HEARTBEAT_BEYOND_SKEW",
        ('B', "FUTURE_MEDIAN_ANCHOR_BEYOND_SKEW") => "SHARD_B_FUTURE_MEDIAN_ANCHOR_BEYOND_SKEW",
        ('B', "FUTURE_MEDIAN_HEARTBEAT_BEYOND_SKEW") => "SHARD_B_FUTURE_MEDIAN_HEARTBEAT_BEYOND_SKEW",
        ('B', "FUTURE_QUORUM_HEARTBEAT") => "SHARD_B_FUTURE_QUORUM_HEARTBEAT",
        ('B', "FUTURE_WATERMARK_BEYOND_SKEW") => "SHARD_B_FUTURE_WATERMARK_BEYOND_SKEW",
        ('B', "FUTURE_WATERMARK_LEASE") => "SHARD_B_FUTURE_WATERMARK_LEASE",
        ('B', "GATE_DISABLED_ALLOW") => "SHARD_B_GATE_DISABLED_ALLOW",
        ('B', "HB_HLC_DRIFT_EXCEEDED") => "SHARD_B_HB_HLC_DRIFT_EXCEEDED",
        ('B', "HOP_LIMIT_EXCEEDED") => "SHARD_B_HOP_LIMIT_EXCEEDED",
        ('B', "HORIZON_EXCEEDS_UNBONDING_WINDOW") => "SHARD_B_HORIZON_EXCEEDS_UNBONDING_WINDOW",
        ('B', "INSUFFICIENT_NEW_QUORUM_ENDORSEMENT") => "SHARD_B_INSUFFICIENT_NEW_QUORUM_ENDORSEMENT",
        ('B', "INSUFFICIENT_OLD_QUORUM_ENDORSEMENT") => "SHARD_B_INSUFFICIENT_OLD_QUORUM_ENDORSEMENT",
        ('B', "INVALID_AGGREGATED_LINK_SIGNATURE") => "SHARD_B_INVALID_AGGREGATED_LINK_SIGNATURE",
        ('B', "INVALID_HANDOFF_SIGNATURE") => "SHARD_B_INVALID_HANDOFF_SIGNATURE",
        ('B', "INVALID_QUORUM_ATTESTATION") => "SHARD_B_INVALID_QUORUM_ATTESTATION",
        ('B', "INVALID_SAMPLE_SIGNATURE") => "SHARD_B_INVALID_SAMPLE_SIGNATURE",
        ('B', "INVALID_WATERMARK_SIGNATURE") => "SHARD_B_INVALID_WATERMARK_SIGNATURE",
        ('B', "JOINT_OBSERVATION_LEAK") => "SHARD_B_JOINT_OBSERVATION_LEAK",
        ('B', "LABEL_DOMINANCE_DENY") => "SHARD_B_LABEL_DOMINANCE_DENY",
        ('B', "LABEL_SAFE") => "SHARD_B_LABEL_SAFE",
        ('B', "LABEL_VIOLATION") => "SHARD_B_LABEL_VIOLATION",
        ('B', "LINK_CHURN_LIMIT_EXCEEDED") => "SHARD_B_LINK_CHURN_LIMIT_EXCEEDED",
        ('B', "MALFORMED_ANCHOR_STATE") => "SHARD_B_MALFORMED_ANCHOR_STATE",
        ('B', "MALFORMED_HANDOFF_LINK") => "SHARD_B_MALFORMED_HANDOFF_LINK",
        ('B', "MALFORMED_HANDOFF_ROSTER") => "SHARD_B_MALFORMED_HANDOFF_ROSTER",
        ('B', "MODEL_ERROR") => "SHARD_B_MODEL_ERROR",
        ('B', "MODEL_TIMEOUT") => "SHARD_B_MODEL_TIMEOUT",
        ('B', "MULTIHOP_LABEL_VIOLATION") => "SHARD_B_MULTIHOP_LABEL_VIOLATION",
        ('B', "NEW_QUORUM_ENDORSEMENT_MISSING") => "SHARD_B_NEW_QUORUM_ENDORSEMENT_MISSING",
        ('B', "NON_CONTIGUOUS_EPOCH_CHAIN") => "SHARD_B_NON_CONTIGUOUS_EPOCH_CHAIN",
        ('B', "NON_MONOTONIC_EPOCH_TRANSITION") => "SHARD_B_NON_MONOTONIC_EPOCH_TRANSITION",
        ('B', "NO_POLICY_CONFLICT") => "SHARD_B_NO_POLICY_CONFLICT",
        ('B', "OBSERVATION_LIMIT") => "SHARD_B_OBSERVATION_LIMIT",
        ('B', "OBS_CHECK_DISABLED") => "SHARD_B_OBS_CHECK_DISABLED",
        ('B', "OBS_NO_MODEL") => "SHARD_B_OBS_NO_MODEL",
        ('B', "OBS_SAFE") => "SHARD_B_OBS_SAFE",
        ('B', "OLD_QUORUM_AUTHORIZATION_MISSING") => "SHARD_B_OLD_QUORUM_AUTHORIZATION_MISSING",
        ('B', "OMISSION_SIDE_CHANNEL") => "SHARD_B_OMISSION_SIDE_CHANNEL",
        ('B', "PENDING") => "SHARD_B_PENDING",
        ('B', "POLICY_CONFLICT") => "SHARD_B_POLICY_CONFLICT",
        ('B', "PREFIX_CHURN_BUDGET_EXCEEDED") => "SHARD_B_PREFIX_CHURN_BUDGET_EXCEEDED",
        ('B', "PREFIX_LINK_CHURN_LIMIT_EXCEEDED") => "SHARD_B_PREFIX_LINK_CHURN_LIMIT_EXCEEDED",
        ('B', "PREFIX_SEAL_POSTERIOR_CORRUPTION") => "SHARD_B_PREFIX_SEAL_POSTERIOR_CORRUPTION",
        ('B', "PREFIX_UNBONDING_FLOOR_VIOLATED") => "SHARD_B_PREFIX_UNBONDING_FLOOR_VIOLATED",
        ('B', "PROVENANCE_STRIPPED") => "SHARD_B_PROVENANCE_STRIPPED",
        ('B', "QUORUM_CLEARANCE_DENIED") => "SHARD_B_QUORUM_CLEARANCE_DENIED",
        ('B', "QUORUM_DUPLICATE_SPOOF") => "SHARD_B_QUORUM_DUPLICATE_SPOOF",
        ('B', "QUORUM_INSUFFICIENT") => "SHARD_B_QUORUM_INSUFFICIENT",
        ('B', "QUORUM_INVALID_THRESHOLD") => "SHARD_B_QUORUM_INVALID_THRESHOLD",
        ('B', "QUORUM_UNDERFLOW") => "SHARD_B_QUORUM_UNDERFLOW",
        ('B', "RECIPIENT_REVOKED") => "SHARD_B_RECIPIENT_REVOKED",
        ('B', "REEVAL_POLICY_DENIED") => "SHARD_B_REEVAL_POLICY_DENIED",
        ('B', "REJECTED") => "SHARD_B_REJECTED",
        ('B', "RELAY_HOP_LIMIT_EXCEEDED") => "SHARD_B_RELAY_HOP_LIMIT_EXCEEDED",
        ('B', "REVOKED_SIGNER_IN_COMPRESSED_LINK") => "SHARD_B_REVOKED_SIGNER_IN_COMPRESSED_LINK",
        ('B', "REVOKED_SIGNER_IN_NEW_ROSTER") => "SHARD_B_REVOKED_SIGNER_IN_NEW_ROSTER",
        ('B', "REVOKED_SIGNER_IN_TARGET_ROSTER") => "SHARD_B_REVOKED_SIGNER_IN_TARGET_ROSTER",
        ('B', "SENDER_REVOKED") => "SHARD_B_SENDER_REVOKED",
        ('B', "SENDER_SELECTION_LEAK") => "SHARD_B_SENDER_SELECTION_LEAK",
        ('B', "SKEW_CLEARANCE_DENIED") => "SHARD_B_SKEW_CLEARANCE_DENIED",
        ('B', "SPLIT_BRAIN_HANDOFF_CERTIFICATES") => "SHARD_B_SPLIT_BRAIN_HANDOFF_CERTIFICATES",
        ('B', "STALE_CLEARANCE_CREDENTIAL") => "SHARD_B_STALE_CLEARANCE_CREDENTIAL",
        ('B', "STALE_DECLASS_EPOCH") => "SHARD_B_STALE_DECLASS_EPOCH",
        ('B', "STALE_EPOCH") => "SHARD_B_STALE_EPOCH",
        ('B', "STALE_EPOCH_CREDENTIAL") => "SHARD_B_STALE_EPOCH_CREDENTIAL",
        ('B', "STALE_HB_HLC_REPLAY") => "SHARD_B_STALE_HB_HLC_REPLAY",
        ('B', "STALE_HEARTBEAT_SEQ_REPLAY") => "SHARD_B_STALE_HEARTBEAT_SEQ_REPLAY",
        ('B', "STALE_LOCAL_EPOCH") => "SHARD_B_STALE_LOCAL_EPOCH",
        ('B', "STALE_OR_FUTURE_ADVANCE_CERT") => "SHARD_B_STALE_OR_FUTURE_ADVANCE_CERT",
        ('B', "STALE_OR_REVOKED_SIGNER_SAMPLE") => "SHARD_B_STALE_OR_REVOKED_SIGNER_SAMPLE",
        ('B', "STALE_OR_REVOKED_TARGET_SIGNER") => "SHARD_B_STALE_OR_REVOKED_TARGET_SIGNER",
        ('B', "STALE_POST_ROTATION_EPOCH_SAMPLE") => "SHARD_B_STALE_POST_ROTATION_EPOCH_SAMPLE",
        ('B', "STALE_PROVENANCE_EPOCH") => "SHARD_B_STALE_PROVENANCE_EPOCH",
        ('B', "STALE_QUORUM_FLOOR_EPOCH") => "SHARD_B_STALE_QUORUM_FLOOR_EPOCH",
        ('B', "STALE_SAMPLE_EPOCH_REPLAY") => "SHARD_B_STALE_SAMPLE_EPOCH_REPLAY",
        ('B', "STALE_SAMPLE_SEQ_REPLAY") => "SHARD_B_STALE_SAMPLE_SEQ_REPLAY",
        ('B', "STALE_TARGET_EPOCH_SAMPLE") => "SHARD_B_STALE_TARGET_EPOCH_SAMPLE",
        ('B', "STALE_WATERMARK_EPOCH") => "SHARD_B_STALE_WATERMARK_EPOCH",
        ('B', "STALE_WATERMARK_SEQ_REPLAY") => "SHARD_B_STALE_WATERMARK_SEQ_REPLAY",
        ('B', "STALE_WM_HLC_REPLAY") => "SHARD_B_STALE_WM_HLC_REPLAY",
        ('B', "STOCHASTIC_ALLOW") => "SHARD_B_STOCHASTIC_ALLOW",
        ('B', "STOCHASTIC_DECLASS_APPROVAL_MISSING") => "SHARD_B_STOCHASTIC_DECLASS_APPROVAL_MISSING",
        ('B', "STOCHASTIC_INVALID_BUDGET") => "SHARD_B_STOCHASTIC_INVALID_BUDGET",
        ('B', "STOCHASTIC_KERNEL_NOT_ROW_STOCHASTIC") => "SHARD_B_STOCHASTIC_KERNEL_NOT_ROW_STOCHASTIC",
        ('B', "STOCHASTIC_LABEL_DOMINANCE_VIOLATION") => "SHARD_B_STOCHASTIC_LABEL_DOMINANCE_VIOLATION",
        ('B', "STOCHASTIC_POSTERIOR_BUDGET_EXCEEDED") => "SHARD_B_STOCHASTIC_POSTERIOR_BUDGET_EXCEEDED",
        ('B', "STOCHASTIC_SECRET_BIASED_KERNEL") => "SHARD_B_STOCHASTIC_SECRET_BIASED_KERNEL",
        ('B', "TAMPERED_COMPACTION_CERT") => "SHARD_B_TAMPERED_COMPACTION_CERT",
        ('B', "TARGET_EPOCH_MISMATCH") => "SHARD_B_TARGET_EPOCH_MISMATCH",
        ('B', "TARGET_EPOCH_OUT_OF_HORIZON") => "SHARD_B_TARGET_EPOCH_OUT_OF_HORIZON",
        ('B', "TARGET_ROSTER_DIGEST_MISMATCH") => "SHARD_B_TARGET_ROSTER_DIGEST_MISMATCH",
        ('B', "TRIMMED_CORE_DISPERSION_EXCEEDED") => "SHARD_B_TRIMMED_CORE_DISPERSION_EXCEEDED",
        ('B', "UNAPPROVED_DECLASSIFICATION") => "SHARD_B_UNAPPROVED_DECLASSIFICATION",
        ('B', "UNBONDING_FLOOR_VIOLATED") => "SHARD_B_UNBONDING_FLOOR_VIOLATED",
        ('B', "UNJUSTIFIED_LINK_REVOCATION") => "SHARD_B_UNJUSTIFIED_LINK_REVOCATION",
        ('B', "UNJUSTIFIED_REVOCATION") => "SHARD_B_UNJUSTIFIED_REVOCATION",
        ('B', "UNTRUSTED_CHECKPOINT_SOURCE") => "SHARD_B_UNTRUSTED_CHECKPOINT_SOURCE",
        ('B', "UNVERIFIED_PREFIX_COMPACTION") => "SHARD_B_UNVERIFIED_PREFIX_COMPACTION",
        ('B', "WM_HLC_DRIFT_EXCEEDED") => "SHARD_B_WM_HLC_DRIFT_EXCEEDED",
        ('A', _) => "SHARD_A_ADVANCE_REJECTED",
        _ => "SHARD_B_ADVANCE_REJECTED",
    }
}

pub struct MultiShardCompactionOwnedDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn allow_multi_shard_compaction(
    req: &MultiShardCompactionRequest,
    policy: &MultiShardCompactionPolicy,
) -> MultiShardCompactionOwnedDecision {
    let base_preset = Policy {
        label_join: policy.enforce_label_join,
        owner_approval: policy.enforce_chain_authorization,
        sender_metadata: policy.enforce_joint_consistency,
        cumulative_ledger: policy.enforce_dispersion_lease,
        latest_epoch: policy.enforce_seq_epoch_freshness,
        gate_enabled: true,
        id: "AC18",
    };
    let inner_policy = equivocation_quorum_clock_policy_from_preset(&base_preset);
    let ca_policy = checkpoint_advance_policy_from_preset(&base_preset);

    let probe = allow_equivocation_quorum_clock(&req.base_probe, &inner_policy);
    let effective_label = probe.effective_label;
    let deny = |code: &'static str| MultiShardCompactionOwnedDecision {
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

    // A3: cross-view bridge receipt consistency & shard identity separation (T18.2)
    if policy.enforce_joint_consistency {
        let views_match = match (&req.receipt_a, &req.receipt_b) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        };
        if !views_match {
            return deny("CROSS_SHARD_BRIDGE_RECEIPT_DIVERGENCE");
        }
        if req.shard_a.shard_id == req.shard_b.shard_id {
            return deny("SHARD_ID_COLLISION");
        }
    }

    // Shard-local AC-17 advances, each under its own unbonding floor (T18.1)
    let res_a = allow_checkpoint_advance(&req.shard_a.local, &ca_policy);
    if !res_a.allow {
        return deny(shard_code('A', res_a.code));
    }
    let res_b = allow_checkpoint_advance(&req.shard_b.local, &ca_policy);
    if !res_b.allow {
        return deny(shard_code('B', res_b.code));
    }

    let empty_receipt = BridgeReceipt {
        source_shard_id: 0.0,
        dest_shard_id: 0.0,
        origin_epoch: 0.0,
        issued_at_epoch: 0.0,
        source_anchor_epoch: 0.0,
        dest_anchor_epoch: 0.0,
        source_anchor_hash: 0.0,
        dest_anchor_hash: 0.0,
        provenance_digest: 0.0,
        signer_id: 0.0,
        signer_retired: false,
        signer_retired_at_epoch: 0.0,
        receipt_verified: false,
        quorum_signatures: 0.0,
        quorum_threshold: 0.0,
        roster_size: 0.0,
    };
    let r = req.receipt_a.as_ref().unwrap_or(&empty_receipt);
    let a = &req.shard_a;
    let b = &req.shard_b;
    let joint = &req.joint_seal;

    // A2: bridge receipt verification & quorum certification (T18.1)
    if policy.enforce_chain_authorization {
        if req.receipt_a.is_none() || !r.receipt_verified {
            return deny("BRIDGE_RECEIPT_UNVERIFIED");
        }
        if !bridge_quorum_certified(r) {
            return deny("BRIDGE_QUORUM_UNCERTIFIED");
        }
    }

    // A4: anchor binding & joint-seal digest commitment (T18.2)
    if policy.enforce_dispersion_lease {
        if r.source_shard_id != a.shard_id
            || r.dest_shard_id != b.shard_id
            || r.source_anchor_epoch != a.cert_new_checkpoint_epoch
            || r.dest_anchor_epoch != b.cert_new_checkpoint_epoch
            || r.source_anchor_hash != a.cert_compacted_anchor_hash
            || r.dest_anchor_hash != b.cert_compacted_anchor_hash
        {
            return deny("BRIDGE_RECEIPT_ANCHOR_MISMATCH");
        }
        if joint.sealed_bridge_digest != r.provenance_digest
            || joint.source_unbonding_floor != a.unbonding_floor
            || joint.dest_unbonding_floor != b.unbonding_floor
        {
            return deny("JOINT_SEAL_DIGEST_MISMATCH");
        }
    }

    // A5: origin liveness, joint-seal ordering, joint deadline, retired-signer seal (T18.1)
    if policy.enforce_seq_epoch_freshness {
        if r.origin_epoch < a.cert_new_checkpoint_epoch {
            return deny("STALE_ORIGIN_EPOCH");
        }
        let js = joint.joint_seal_epoch;
        if js < a.cert_certified_at_epoch
            || js < b.cert_certified_at_epoch
            || js < r.issued_at_epoch
            || js > req.current_epoch
        {
            return deny("JOINT_SEAL_EPOCH_OUT_OF_ORDER");
        }
        if js > joint_unbonding_deadline(
            r.origin_epoch,
            b.cert_new_checkpoint_epoch,
            a.unbonding_floor,
            b.unbonding_floor,
        ) {
            return deny("CROSS_SHARD_JOINT_UNBONDING_DEADLINE_EXCEEDED");
        }
        if r.signer_retired {
            let retired_at = r.signer_retired_at_epoch;
            if r.issued_at_epoch > retired_at || js > retired_at + a.unbonding_floor {
                return deny("RETIRED_SHARD_SIGNER_CROSS_SHARD_FORGERY");
            }
        }
    }

    MultiShardCompactionOwnedDecision {
        allow: true,
        code: "ALLOW_MULTI_SHARD_COMPACTION_COUPLING",
        effective_label: res_b.effective_label,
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

fn parse_receipt(v: Option<&Json>) -> Option<BridgeReceipt> {
    let o = v?;
    if matches!(o, Json::Null) {
        return None;
    }
    Some(BridgeReceipt {
        source_shard_id: js_num(o.get("sourceShardId")),
        dest_shard_id: js_num(o.get("destShardId")),
        origin_epoch: js_num(o.get("originEpoch")),
        issued_at_epoch: js_num(o.get("issuedAtEpoch")),
        source_anchor_epoch: js_num(o.get("sourceAnchorEpoch")),
        dest_anchor_epoch: js_num(o.get("destAnchorEpoch")),
        source_anchor_hash: js_num(o.get("sourceAnchorHash")),
        dest_anchor_hash: js_num(o.get("destAnchorHash")),
        provenance_digest: js_num(o.get("provenanceDigest")),
        signer_id: js_num(o.get("signerId")),
        signer_retired: js_bool(o.get("signerRetired")),
        signer_retired_at_epoch: js_num(o.get("signerRetiredAtEpoch")),
        receipt_verified: js_bool(o.get("receiptVerified")),
        quorum_signatures: js_num(o.get("quorumSignatures")),
        quorum_threshold: js_num(o.get("quorumThreshold")),
        roster_size: js_num(o.get("rosterSize")),
    })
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

fn parse_shard(base: Option<&Json>, shard: Option<&Json>) -> ShardAdvance {
    let merged = merge_shard(base, shard);
    let cert = merged.get("advanceCertA");
    ShardAdvance {
        shard_id: js_num(shard.and_then(|s| s.get("shardId"))),
        unbonding_floor: js_num(shard.and_then(|s| s.get("unbondingFloor"))),
        cert_new_checkpoint_epoch: js_num(cert.and_then(|c| c.get("newCheckpointEpoch"))),
        cert_certified_at_epoch: js_num(cert.and_then(|c| c.get("certifiedAtEpoch"))),
        cert_compacted_anchor_hash: js_num(cert.and_then(|c| c.get("compactedAnchorHash"))),
        local: ca_request_from_json(&merged),
    }
}

pub fn request_from_json(v: &Json) -> MultiShardCompactionRequest {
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
    let receipt_a = parse_receipt(v.get("bridgeReceiptA"));
    let receipt_b = if v.get("bridgeReceiptB").is_some() {
        parse_receipt(v.get("bridgeReceiptB"))
    } else {
        receipt_a.clone()
    };
    let j = v.get("jointSeal");
    MultiShardCompactionRequest {
        base_entries_empty,
        base_relay_hop_count,
        base_max_relay_hops,
        base_probe: crate::equivocation_quorum_clock::request_from_json(base),
        current_epoch,
        shard_a: parse_shard(Some(base), v.get("shardA")),
        shard_b: parse_shard(Some(base), v.get("shardB")),
        receipt_a,
        receipt_b,
        joint_seal: JointSeal {
            joint_seal_epoch: js_num(j.and_then(|x| x.get("jointSealEpoch"))),
            sealed_bridge_digest: js_num(j.and_then(|x| x.get("sealedBridgeDigest"))),
            source_unbonding_floor: js_num(j.and_then(|x| x.get("sourceUnbondingFloor"))),
            dest_unbonding_floor: js_num(j.and_then(|x| x.get("destUnbondingFloor"))),
        },
    }
}
