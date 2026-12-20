//! AC-5: Cross-room composition, fixed-horizon multi-room dummy-slot padding,
//! and unified composed reference monitor (T5.1-T5.3, AML-005).
//! Zero external dependencies, `#![forbid(unsafe_code)]`.

use std::collections::BTreeSet;
use crate::approval::ApprovalOutcome;
use crate::json::Json;
use crate::{Level, Policy};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RoomSlotSpec {
    pub room_id: String,
    pub active_slots: u64,
    pub horizon_slots: u64,
    pub padded: bool,
}

impl RoomSlotSpec {
    pub fn is_valid(&self) -> bool {
        self.padded && self.horizon_slots > 0 && self.active_slots <= self.horizon_slots
    }

    pub fn dummy_slots(&self) -> u64 {
        if self.padded && self.horizon_slots >= self.active_slots {
            self.horizon_slots - self.active_slots
        } else {
            0
        }
    }
}

/// Pad a raw room event trace to exact public horizon_slots using dummy_tag.
pub fn pad_room_trace(events: &[u64], horizon_slots: usize, dummy_tag: u64) -> Vec<u64> {
    let mut out: Vec<u64> = events.iter().copied().take(horizon_slots).collect();
    while out.len() < horizon_slots {
        out.push(dummy_tag);
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposedCredential {
    pub principal_id: String,
    pub issued_epoch: u64,
    pub revoked_at: Option<u64>,
    pub granted_level: Level,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposedClearanceSchedule {
    pub issued_clearance: Level,
    pub current_clearance: Level,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposedQuorumGrant {
    pub approvers: Vec<String>,
    pub required_quorum: usize,
    pub target_epoch: u64,
    pub scope_hash: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposedApproval {
    pub outcome: ApprovalOutcome,
    pub latency_slots: u64,
    pub slot_cadence: u64,
    pub emits_direct_outcome: bool,
    pub payload_scope_hash: String,
    pub grant: ComposedQuorumGrant,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposedContext {
    pub payload_label: Level,
    pub provenance_labels: Vec<Level>,
    pub recipient_clearance: Level,
    pub sender_masked: bool,
    pub current_epoch: u64,
    pub presented_epoch: u64,
    pub credential: ComposedCredential,
    pub clearance_schedule: ComposedClearanceSchedule,
    pub cross_epoch_coalition: bool,
    pub approval: ComposedApproval,
    pub rooms: Vec<RoomSlotSpec>,
    pub cross_room_length_leak: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ComposedPolicy {
    pub enforce_label_join: bool,
    pub enforce_owner_approval: bool,
    pub enforce_sender_metadata: bool,
    pub enforce_cumulative_ledger: bool,
    pub enforce_latest_epoch: bool,
}

impl ComposedPolicy {
    pub const FULL: Self = Self {
        enforce_label_join: true,
        enforce_owner_approval: true,
        enforce_sender_metadata: true,
        enforce_cumulative_ledger: true,
        enforce_latest_epoch: true,
    };
}

pub fn composed_policy_from_preset(p: &Policy) -> ComposedPolicy {
    if !p.gate_enabled {
        return ComposedPolicy {
            enforce_label_join: false,
            enforce_owner_approval: false,
            enforce_sender_metadata: false,
            enforce_cumulative_ledger: false,
            enforce_latest_epoch: false,
        };
    }
    ComposedPolicy {
        enforce_label_join: p.label_join,
        enforce_owner_approval: p.owner_approval,
        enforce_sender_metadata: p.sender_metadata,
        enforce_cumulative_ledger: p.cumulative_ledger,
        enforce_latest_epoch: p.latest_epoch,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComposedDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
    pub failed_layer: Option<&'static str>,
}

pub fn join_levels(levels: &[Level]) -> Level {
    levels.iter().copied().fold(Level::Public, Level::join)
}

pub fn distinct_approvers(approvers: &[String]) -> usize {
    approvers.iter().map(|s| s.as_str()).collect::<BTreeSet<_>>().len()
}

pub fn total_dummy_slots(rooms: &[RoomSlotSpec]) -> u64 {
    rooms.iter().map(RoomSlotSpec::dummy_slots).sum()
}

pub fn total_horizon_slots(rooms: &[RoomSlotSpec]) -> u64 {
    rooms.iter().map(|r| r.horizon_slots).sum()
}

/// Evaluate unified 5-layer composed reference monitor (AC-1 through AC-5).
pub fn allow_composed(ctx: &ComposedContext, pol: &ComposedPolicy) -> ComposedDecision {
    let provenance_label = join_levels(&ctx.provenance_labels);
    let effective_label = ctx.payload_label.join(provenance_label);

    // Layer 1 (AC-3): Epoch-monotone revocation & clearance schedule
    if pol.enforce_latest_epoch {
        if let Some(rev) = ctx.credential.revoked_at {
            if rev <= ctx.current_epoch {
                return ComposedDecision {
                    allow: false,
                    code: "COMP_EPOCH_REVOKED",
                    effective_label,
                    failed_layer: Some("AC-3"),
                };
            }
        }
        if ctx.presented_epoch != ctx.current_epoch {
            return ComposedDecision {
                allow: false,
                code: "COMP_EPOCH_MISMATCH",
                effective_label,
                failed_layer: Some("AC-3"),
            };
        }
        if !ctx.credential.granted_level.leq(ctx.clearance_schedule.current_clearance)
            || !ctx.payload_label.leq(ctx.clearance_schedule.current_clearance)
        {
            return ComposedDecision {
                allow: false,
                code: "COMP_STALE_CLEARANCE",
                effective_label,
                failed_layer: Some("AC-3"),
            };
        }
        if ctx.cross_epoch_coalition {
            return ComposedDecision {
                allow: false,
                code: "COMP_CROSS_EPOCH_COALITION",
                effective_label,
                failed_layer: Some("AC-3"),
            };
        }
    }

    // Layer 2 (AC-4): Decoupled constant-slot quorum approval
    if pol.enforce_owner_approval {
        let ap = &ctx.approval;
        if ap.emits_direct_outcome || ap.slot_cadence == 0 || ap.latency_slots != ap.slot_cadence {
            return ComposedDecision {
                allow: false,
                code: "COMP_APPROVAL_ORACLE_LEAK",
                effective_label,
                failed_layer: Some("AC-4"),
            };
        }
        if ap.outcome != ApprovalOutcome::Approved {
            return ComposedDecision {
                allow: false,
                code: "COMP_APPROVAL_NOT_APPROVED",
                effective_label,
                failed_layer: Some("AC-4"),
            };
        }
        let distinct = distinct_approvers(&ap.grant.approvers);
        let scope_match = !ap.grant.scope_hash.is_empty()
            && ap.grant.scope_hash == ap.payload_scope_hash;
        if ap.grant.required_quorum == 0
            || distinct < ap.grant.required_quorum
            || ap.grant.target_epoch != ctx.current_epoch
            || !scope_match
        {
            return ComposedDecision {
                allow: false,
                code: "COMP_APPROVAL_QUORUM_INVALID",
                effective_label,
                failed_layer: Some("AC-4"),
            };
        }
    }

    // Layer 3 (AC-1 + AC-2): Payload lattice & transitive multi-hop provenance join
    if pol.enforce_label_join {
        if !provenance_label.leq(ctx.recipient_clearance) {
            return ComposedDecision {
                allow: false,
                code: "COMP_PROVENANCE_LABEL_EXCEEDED",
                effective_label,
                failed_layer: Some("AC-2"),
            };
        }
        if !ctx.payload_label.leq(ctx.recipient_clearance) {
            return ComposedDecision {
                allow: false,
                code: "COMP_PAYLOAD_LABEL_EXCEEDED",
                effective_label,
                failed_layer: Some("AC-1"),
            };
        }
    }

    // Layer 4 (AC-1): Sender-selection metadata masking
    if pol.enforce_sender_metadata && !ctx.sender_masked {
        return ComposedDecision {
            allow: false,
            code: "COMP_SENDER_UNMASKED",
            effective_label,
            failed_layer: Some("AC-1"),
        };
    }

    // Layer 5 (AC-5): Fixed-horizon multi-room dummy-slot padding & cross-room length-channel closure
    if pol.enforce_cumulative_ledger {
        if ctx.rooms.is_empty() || !ctx.rooms.iter().all(RoomSlotSpec::is_valid) {
            return ComposedDecision {
                allow: false,
                code: "COMP_ROOM_UNPADDED",
                effective_label,
                failed_layer: Some("AC-5"),
            };
        }
        if ctx.cross_room_length_leak {
            return ComposedDecision {
                allow: false,
                code: "COMP_CROSS_ROOM_LENGTH_LEAK",
                effective_label,
                failed_layer: Some("AC-5"),
            };
        }
    }

    ComposedDecision {
        allow: true,
        code: "COMP_COMPOSED_ALLOW",
        effective_label,
        failed_layer: None,
    }
}

fn parse_level(v: &Json) -> Level {
    match v.as_str().unwrap_or("SECRET") {
        "PUBLIC" => Level::Public,
        "INTERNAL" => Level::Internal,
        "CONFIDENTIAL" => Level::Confidential,
        _ => Level::Secret,
    }
}

fn parse_outcome(v: &Json) -> ApprovalOutcome {
    match v.as_str().unwrap_or("PENDING") {
        "APPROVED" => ApprovalOutcome::Approved,
        "REJECTED" => ApprovalOutcome::Rejected,
        "EXPIRED" => ApprovalOutcome::Expired,
        _ => ApprovalOutcome::Pending,
    }
}

pub fn context_from_json(v: &Json) -> ComposedContext {
    let provenance_labels = v
        .get("provenanceLabels")
        .and_then(|x| x.as_arr())
        .map(|arr| arr.iter().map(parse_level).collect())
        .unwrap_or_default();

    let cred = v.get("credential").unwrap();
    let revoked_at = cred
        .get("revokedAt")
        .and_then(|x| x.as_f64())
        .map(|n| n as u64);

    let sched = v.get("clearanceSchedule").unwrap();
    let ap = v.get("approval").unwrap();
    let grant = ap.get("grant").unwrap();
    let approvers = grant
        .get("approvers")
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default();

    let rooms = v
        .get("rooms")
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .map(|r| RoomSlotSpec {
                    room_id: r
                        .get("roomId")
                        .and_then(|x| x.as_str())
                        .unwrap_or("")
                        .to_string(),
                    active_slots: r.get("activeSlots").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
                    horizon_slots: r.get("horizonSlots").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
                    padded: r.get("padded").and_then(|x| x.as_bool()).unwrap_or(false),
                })
                .collect()
        })
        .unwrap_or_default();

    ComposedContext {
        payload_label: parse_level(v.get("payloadLabel").unwrap()),
        provenance_labels,
        recipient_clearance: parse_level(v.get("recipientClearance").unwrap()),
        sender_masked: v.get("senderMasked").and_then(|x| x.as_bool()).unwrap_or(false),
        current_epoch: v.get("currentEpoch").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        presented_epoch: v.get("presentedEpoch").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        credential: ComposedCredential {
            principal_id: cred
                .get("principalId")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string(),
            issued_epoch: cred.get("issuedEpoch").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
            revoked_at,
            granted_level: parse_level(cred.get("grantedLevel").unwrap()),
        },
        clearance_schedule: ComposedClearanceSchedule {
            issued_clearance: parse_level(sched.get("issuedClearance").unwrap()),
            current_clearance: parse_level(sched.get("currentClearance").unwrap()),
        },
        cross_epoch_coalition: v
            .get("crossEpochCoalition")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
        approval: ComposedApproval {
            outcome: parse_outcome(ap.get("outcome").unwrap()),
            latency_slots: ap.get("latencySlots").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
            slot_cadence: ap.get("slotCadence").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
            emits_direct_outcome: ap
                .get("emitsDirectOutcome")
                .and_then(|x| x.as_bool())
                .unwrap_or(false),
            payload_scope_hash: ap
                .get("payloadScopeHash")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string(),
            grant: ComposedQuorumGrant {
                approvers,
                required_quorum: grant
                    .get("requiredQuorum")
                    .and_then(|x| x.as_f64())
                    .unwrap_or(0.0) as usize,
                target_epoch: grant
                    .get("targetEpoch")
                    .and_then(|x| x.as_f64())
                    .unwrap_or(0.0) as u64,
                scope_hash: grant
                    .get("scopeHash")
                    .and_then(|x| x.as_str())
                    .unwrap_or("")
                    .to_string(),
            },
        },
        rooms,
        cross_room_length_leak: v
            .get("crossRoomLengthLeak")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
    }
}
