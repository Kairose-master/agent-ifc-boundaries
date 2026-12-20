//! Dynamic Coalition & Post-Hoc Revocation / Epoch Boundary Enforcement (AC-3 / H-03 & H-12).
//!
//! Pure, dependency-free, #![forbid(unsafe_code)] implementation mirroring:
//!   - Node.js: agent-message-lab/enforcement/epoch.mjs
//!   - Lean 4:  agent-ifc-boundaries/lean/AC/Revocation.lean (T3.1 & T3.2)

use crate::json::Json;
use crate::{Level, Policy};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Credential {
    pub principal_id: String,
    pub issued_epoch: u64,
    pub revoked_at: Option<u64>,
    pub granted_level: Level,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClearanceSchedule {
    pub current_clearance: Level,
    pub issued_clearance: Level,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochRequest {
    pub current_epoch: u64,
    pub presented_epoch: u64,
    pub credential: Credential,
    pub clearance_schedule: ClearanceSchedule,
    pub payload_label: Level,
    pub prior_transcript_epoch: Option<u64>,
    pub prior_transcript_label: Option<Level>,
    pub reissued: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpochPolicy {
    pub enforce_revocation: bool,
    pub enforce_epoch_binding: bool,
    pub enforce_clearance_drop: bool,
    pub enforce_cross_epoch_horizon: bool,
    pub enforce_label_join: bool,
}

impl EpochPolicy {
    pub const FULL: EpochPolicy = EpochPolicy {
        enforce_revocation: true,
        enforce_epoch_binding: true,
        enforce_clearance_drop: true,
        enforce_cross_epoch_horizon: true,
        enforce_label_join: true,
    };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochDecision {
    pub allow: bool,
    pub decision: &'static str,
    pub code: &'static str,
    pub effective_clearance: Level,
    pub payload_label: Level,
}

pub fn parse_four_level(s: &str) -> Level {
    match s.trim().to_ascii_uppercase().as_str() {
        "PUBLIC" => Level::Public,
        "INTERNAL" => Level::Internal,
        "CONFIDENTIAL" => Level::Confidential,
        "SECRET" => Level::Secret,
        _ => Level::Public,
    }
}

/// True iff credential was revoked at or before current_epoch (Lean AC.Revocation.isRevokedAt).
pub fn is_credential_revoked(cred: &Credential, current_epoch: u64) -> bool {
    match cred.revoked_at {
        None => false,
        Some(r) => r <= current_epoch,
    }
}

/// True iff the request presents a revoked or stale credential.
pub fn is_credential_stale(req: &EpochRequest) -> bool {
    if is_credential_revoked(&req.credential, req.current_epoch) {
        return true;
    }
    if req.presented_epoch != req.current_epoch {
        return true;
    }
    if req.credential.issued_epoch > req.current_epoch {
        return true;
    }
    if !req.credential.granted_level.leq(req.clearance_schedule.current_clearance) {
        return true;
    }
    false
}

/// Maps a canonical AC Policy preset to EpochPolicy flags (identical to Node epochPolicyFromPreset).
pub fn epoch_policy_from_preset(p: &Policy) -> EpochPolicy {
    EpochPolicy {
        enforce_revocation: p.latest_epoch,
        enforce_epoch_binding: p.latest_epoch,
        enforce_clearance_drop: p.latest_epoch && p.label_join,
        enforce_cross_epoch_horizon: p.cumulative_ledger && p.latest_epoch,
        enforce_label_join: p.label_join,
    }
}

/// Canonical epoch-bounded delivery gate (Allow_epoch).
/// Decision order (first failing check wins), identical to Node enforcement/epoch.mjs:
///   1. enforce_revocation          -> CREDENTIAL_REVOKED
///   2. enforce_epoch_binding       -> STALE_EPOCH_CREDENTIAL
///   3. enforce_clearance_drop      -> STALE_CLEARANCE_CREDENTIAL
///   4. enforce_cross_epoch_horizon -> CROSS_EPOCH_HORIZON_LEAK
///   5. enforce_label_join          -> EPOCH_LABEL_VIOLATION
///   otherwise                      -> ALLOW_EPOCH_DELIVERY
pub fn allow_epoch_delivery(req: &EpochRequest, policy: &EpochPolicy) -> EpochDecision {
    let cur_clr = req.clearance_schedule.current_clearance;
    let iss_clr = req.clearance_schedule.issued_clearance;
    let payload = req.payload_label;
    let granted = req.credential.granted_level;

    // 1. Revocation permanence (T3.2 Part 1)
    if policy.enforce_revocation && is_credential_revoked(&req.credential, req.current_epoch) {
        return EpochDecision {
            allow: false,
            decision: "DENY",
            code: "CREDENTIAL_REVOKED",
            effective_clearance: cur_clr,
            payload_label: payload,
        };
    }

    // 2. Epoch binding
    if policy.enforce_epoch_binding
        && (req.presented_epoch != req.current_epoch || req.credential.issued_epoch > req.current_epoch)
    {
        return EpochDecision {
            allow: false,
            decision: "DENY",
            code: "STALE_EPOCH_CREDENTIAL",
            effective_clearance: cur_clr,
            payload_label: payload,
        };
    }

    // 3. Clearance-drop monotonicity (T3.2 Part 2b)
    if policy.enforce_clearance_drop && !granted.leq(cur_clr) {
        return EpochDecision {
            allow: false,
            decision: "DENY",
            code: "STALE_CLEARANCE_CREDENTIAL",
            effective_clearance: cur_clr,
            payload_label: payload,
        };
    }

    // 4. Cross-epoch ledger horizon (T3.2 Part 3)
    if policy.enforce_cross_epoch_horizon {
        if let (Some(prior_ep), Some(prior_lbl)) = (req.prior_transcript_epoch, req.prior_transcript_label) {
            if prior_ep < req.current_epoch && !prior_lbl.leq(cur_clr) {
                return EpochDecision {
                    allow: false,
                    decision: "DENY",
                    code: "CROSS_EPOCH_HORIZON_LEAK",
                    effective_clearance: cur_clr,
                    payload_label: payload,
                };
            }
        }
    }

    // 5. Payload label check against effective clearance
    let effective_clr = if policy.enforce_clearance_drop { cur_clr } else { iss_clr };
    if policy.enforce_label_join && (!payload.flows_to(effective_clr) || !payload.flows_to(granted)) {
        return EpochDecision {
            allow: false,
            decision: "DENY",
            code: "EPOCH_LABEL_VIOLATION",
            effective_clearance: effective_clr,
            payload_label: payload,
        };
    }

    EpochDecision {
        allow: true,
        decision: "ALLOW",
        code: "ALLOW_EPOCH_DELIVERY",
        effective_clearance: effective_clr,
        payload_label: payload,
    }
}

fn val_u64(v: Option<&Json>) -> Option<u64> {
    v.and_then(|x| x.as_f64()).and_then(|n| if n >= 0.0 { Some(n as u64) } else { None })
}

pub fn request_from_json(v: &Json) -> EpochRequest {
    let current_epoch = val_u64(v.get("currentEpoch")).unwrap_or(1);
    let presented_epoch = val_u64(v.get("presentedEpoch")).unwrap_or(current_epoch);
    let cred_v = v.get("credential");
    let principal_id = cred_v
        .and_then(|c| c.get("principalId"))
        .and_then(|x| x.as_str())
        .unwrap_or("unknown")
        .to_string();
    let issued_epoch = val_u64(cred_v.and_then(|c| c.get("issuedEpoch"))).unwrap_or(current_epoch);
    let revoked_at = val_u64(cred_v.and_then(|c| c.get("revokedAt")));
    let granted_level = cred_v
        .and_then(|c| c.get("grantedLevel"))
        .and_then(|x| x.as_str())
        .map(parse_four_level)
        .unwrap_or(Level::Public);

    let sched_v = v.get("clearanceSchedule");
    let current_clearance = sched_v
        .and_then(|s| s.get("currentClearance"))
        .and_then(|x| x.as_str())
        .map(parse_four_level)
        .unwrap_or(Level::Public);
    let issued_clearance = sched_v
        .and_then(|s| s.get("issuedClearance"))
        .and_then(|x| x.as_str())
        .map(parse_four_level)
        .unwrap_or(current_clearance);

    let payload_label = v
        .get("payloadLabel")
        .and_then(|x| x.as_str())
        .map(parse_four_level)
        .unwrap_or(Level::Public);

    let prior_transcript_epoch = val_u64(v.get("priorTranscriptEpoch"));
    let prior_transcript_label = v
        .get("priorTranscriptLabel")
        .and_then(|x| x.as_str())
        .map(parse_four_level);
    let reissued = v.get("reissued").and_then(|x| x.as_bool()).unwrap_or(false);

    EpochRequest {
        current_epoch,
        presented_epoch,
        credential: Credential {
            principal_id,
            issued_epoch,
            revoked_at,
            granted_level,
        },
        clearance_schedule: ClearanceSchedule {
            current_clearance,
            issued_clearance,
        },
        payload_label,
        prior_transcript_epoch,
        prior_transcript_label,
        reissued,
    }
}
