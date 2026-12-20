//! Approval-Latency, Rejection/Expiry Oracles & Composable Declassification Quorum
//! Enforcement (AC-4 / H-04, H-05, H-14, H-15, H-16).
//!
//! Pure, dependency-free, #![forbid(unsafe_code)] implementation mirroring:
//!   - Node.js: agent-message-lab/enforcement/approval.mjs
//!   - Lean 4:  agent-ifc-boundaries/lean/AC/Approval.lean (T4.1 & T4.2)

use crate::epoch::parse_four_level;
use crate::json::Json;
use crate::{Level, Policy};
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApprovalOutcome {
    Approved,
    Rejected,
    Expired,
    Pending,
}

impl ApprovalOutcome {
    pub fn parse(s: &str) -> Self {
        match s.trim().to_ascii_uppercase().as_str() {
            "APPROVED" => ApprovalOutcome::Approved,
            "REJECTED" => ApprovalOutcome::Rejected,
            "EXPIRED" => ApprovalOutcome::Expired,
            _ => ApprovalOutcome::Pending,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumGrant {
    pub approvers: Vec<String>,
    pub required_quorum: usize,
    pub target_epoch: u64,
    pub scope_hash: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApprovalRequest {
    pub outcome: ApprovalOutcome,
    pub latency_slots: u64,
    pub slot_cadence: u64,
    pub emits_direct_outcome: bool,
    pub current_epoch: u64,
    pub payload_scope_hash: String,
    pub payload_label: Level,
    pub recipient_clearance: Level,
    pub grant: QuorumGrant,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApprovalPolicy {
    pub enforce_quorum: bool,
    pub enforce_epoch_binding: bool,
    pub enforce_scope_binding: bool,
    pub enforce_decoupled_slot: bool,
}

impl ApprovalPolicy {
    pub const FULL: ApprovalPolicy = ApprovalPolicy {
        enforce_quorum: true,
        enforce_epoch_binding: true,
        enforce_scope_binding: true,
        enforce_decoupled_slot: true,
    };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApprovalDecision {
    pub allow: bool,
    pub decision: &'static str,
    pub code: &'static str,
    pub distinct_approvers: usize,
    pub payload_label: Level,
}

/// Count distinct non-empty approver IDs in a quorum grant.
/// Mirrors Lean 4 AC.Approval.distinctApproverCount and Node distinctApproverCount.
pub fn distinct_approver_count(approvers: &[String]) -> usize {
    let mut seen = HashSet::new();
    for a in approvers {
        let trimmed = a.trim();
        if !trimmed.is_empty() {
            seen.insert(trimmed);
        }
    }
    seen.len()
}

/// True iff the request exhibits an approval oracle risk (direct outcome exposure,
/// non-constant latency, or non-Approved outcome).
pub fn is_approval_oracle_risk(req: &ApprovalRequest) -> bool {
    req.emits_direct_outcome
        || req.latency_slots != req.slot_cadence
        || req.outcome != ApprovalOutcome::Approved
}

/// True iff the quorum grant violates soundness invariants.
pub fn is_quorum_invalid(req: &ApprovalRequest) -> bool {
    if req.outcome != ApprovalOutcome::Approved {
        return true;
    }
    if req.grant.required_quorum < 1 {
        return true;
    }
    if distinct_approver_count(&req.grant.approvers) < req.grant.required_quorum {
        return true;
    }
    if req.grant.target_epoch != req.current_epoch {
        return true;
    }
    if req.grant.scope_hash != req.payload_scope_hash {
        return true;
    }
    false
}

/// Map a canonical Policy preset to an ApprovalPolicy.
pub fn approval_policy_from_preset(p: &Policy) -> ApprovalPolicy {
    ApprovalPolicy {
        enforce_quorum: p.owner_approval,
        enforce_epoch_binding: p.latest_epoch,
        enforce_scope_binding: p.label_join,
        enforce_decoupled_slot: p.sender_metadata && p.cumulative_ledger,
    }
}

/// Canonical decoupled constant-slot quorum approval enforcement.
/// Mirrors Node allowApprovalDelivery and Lean 4 AC.Approval.decoupledQuorumAllow.
pub fn allow_approval_delivery(req: &ApprovalRequest, policy: &ApprovalPolicy) -> ApprovalDecision {
    let distinct_count = distinct_approver_count(&req.grant.approvers);
    let payload_label = req.payload_label;

    // 1. Decoupled constant-slot oracle check
    if policy.enforce_decoupled_slot {
        if req.emits_direct_outcome && req.outcome == ApprovalOutcome::Expired {
            return ApprovalDecision {
                allow: false,
                decision: "DENY",
                code: "APPROVAL_EXPIRY_ORACLE",
                distinct_approvers: distinct_count,
                payload_label,
            };
        }
        if req.emits_direct_outcome && req.outcome == ApprovalOutcome::Rejected {
            return ApprovalDecision {
                allow: false,
                decision: "DENY",
                code: "APPROVAL_REJECTION_ORACLE",
                distinct_approvers: distinct_count,
                payload_label,
            };
        }
        if req.emits_direct_outcome || req.latency_slots != req.slot_cadence {
            return ApprovalDecision {
                allow: false,
                decision: "DENY",
                code: "APPROVAL_LATENCY_ORACLE",
                distinct_approvers: distinct_count,
                payload_label,
            };
        }
    }

    // 2. Outcome & distinct-approver quorum soundness check
    if policy.enforce_quorum {
        if req.outcome != ApprovalOutcome::Approved {
            return ApprovalDecision {
                allow: false,
                decision: "DENY",
                code: "APPROVAL_NOT_APPROVED",
                distinct_approvers: distinct_count,
                payload_label,
            };
        }
        if req.grant.required_quorum < 1 {
            return ApprovalDecision {
                allow: false,
                decision: "DENY",
                code: "QUORUM_INVALID_THRESHOLD",
                distinct_approvers: distinct_count,
                payload_label,
            };
        }
        if distinct_count < req.grant.required_quorum {
            let code = if req.grant.approvers.len() >= req.grant.required_quorum {
                "QUORUM_DUPLICATE_SPOOF"
            } else {
                "QUORUM_INSUFFICIENT"
            };
            return ApprovalDecision {
                allow: false,
                decision: "DENY",
                code,
                distinct_approvers: distinct_count,
                payload_label,
            };
        }
    }

    // 3. Permission epoch binding check
    if policy.enforce_epoch_binding && req.grant.target_epoch != req.current_epoch {
        return ApprovalDecision {
            allow: false,
            decision: "DENY",
            code: "APPROVAL_STALE_EPOCH",
            distinct_approvers: distinct_count,
            payload_label,
        };
    }

    // 4. Payload scope hash binding check
    if policy.enforce_scope_binding && req.grant.scope_hash != req.payload_scope_hash {
        return ApprovalDecision {
            allow: false,
            decision: "DENY",
            code: "APPROVAL_SCOPE_MISMATCH",
            distinct_approvers: distinct_count,
            payload_label,
        };
    }

    ApprovalDecision {
        allow: true,
        decision: "ALLOW",
        code: "ALLOW_DECOUPLED_QUORUM",
        distinct_approvers: distinct_count,
        payload_label,
    }
}

/// Parse an ApprovalRequest from a conformance vector JSON object.
pub fn request_from_json(j: &Json) -> ApprovalRequest {
    let outcome = j
        .get("outcome")
        .and_then(|x| x.as_str())
        .map(ApprovalOutcome::parse)
        .unwrap_or(ApprovalOutcome::Pending);
    let latency_slots = j.get("latencySlots").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64;
    let slot_cadence = j.get("slotCadence").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64;
    let emits_direct_outcome = j.get("emitsDirectOutcome").and_then(|x| x.as_bool()).unwrap_or(false);
    let current_epoch = j.get("currentEpoch").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64;
    let payload_scope_hash = j
        .get("payloadScopeHash")
        .and_then(|x| x.as_str())
        .unwrap_or("")
        .to_string();
    let payload_label = j
        .get("payloadLabel")
        .and_then(|x| x.as_str())
        .map(parse_four_level)
        .unwrap_or(Level::Public);
    let recipient_clearance = j
        .get("recipientClearance")
        .and_then(|x| x.as_str())
        .map(parse_four_level)
        .unwrap_or(Level::Public);

    let g = j.get("grant");
    let approvers = g
        .and_then(|x| x.get("approvers"))
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(|s| s.to_string()))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let required_quorum = g
        .and_then(|x| x.get("requiredQuorum"))
        .and_then(|x| x.as_f64())
        .unwrap_or(0.0) as usize;
    let target_epoch = g
        .and_then(|x| x.get("targetEpoch"))
        .and_then(|x| x.as_f64())
        .unwrap_or(0.0) as u64;
    let scope_hash = g
        .and_then(|x| x.get("scopeHash"))
        .and_then(|x| x.as_str())
        .unwrap_or("")
        .to_string();

    ApprovalRequest {
        outcome,
        latency_slots,
        slot_cadence,
        emits_direct_outcome,
        current_epoch,
        payload_scope_hash,
        payload_label,
        recipient_clearance,
        grant: QuorumGrant {
            approvers,
            required_quorum,
            target_epoch,
            scope_hash,
        },
    }
}
