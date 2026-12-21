//! AC-17 / H-49 Verified Checkpoint-Advance & Sub-Chain Compaction under
//! Sustained Churn-Budget Exhaustion (T17.1-T17.3, AML-017).
//!
//! Single-semantics Rust implementation matching Lean 4 (lean/AC/CheckpointAdvance.lean)
//! and Node (agent-message-lab/enforcement/checkpoint-advance.mjs).
//! Strictly memory-safe (#![forbid(unsafe_code)]) with 0 external dependencies.

use crate::adaptive_horizon::{
    adaptive_horizon_policy_from_preset, allow_adaptive_horizon, effective_deadline, link_deadline,
    request_from_json as ah_request_from_json, total_chain_churn, AdaptiveHorizonRequest,
    AdaptiveLinkMeta,
};
use crate::equivocation_quorum_clock::{
    allow_equivocation_quorum_clock, equivocation_quorum_clock_policy_from_preset,
};
use crate::json::Json;
use crate::{Level, Policy};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointAdvanceCert {
    pub old_checkpoint_epoch: u64,
    pub new_checkpoint_epoch: u64,
    pub certified_at_epoch: u64,
    pub quorum_signatures: u64,
    pub quorum_threshold: u64,
    pub roster_size: u64,
    pub prefix_verified: bool,
    pub sealed_prefix_churn: u64,
    pub prefix_digest_hash: u64,
    pub compacted_anchor_hash: u64,
}

#[derive(Clone, Debug)]
pub struct CheckpointAdvanceRequest {
    pub ah: AdaptiveHorizonRequest,
    pub compaction_enabled: bool,
    pub prior_anchor_epoch: u64,
    pub advance_cert_a: Option<CheckpointAdvanceCert>,
    pub advance_cert_b: Option<CheckpointAdvanceCert>,
    pub prefix_a: Vec<AdaptiveLinkMeta>,
    pub prefix_b: Vec<AdaptiveLinkMeta>,
}

#[derive(Clone, Copy, Debug)]
pub struct CheckpointAdvancePolicy {
    pub enforce_label_join: bool,
    pub enforce_chain_authorization: bool,
    pub enforce_joint_consistency: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckpointAdvanceDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn compacted_total_churn(_prefix: &[AdaptiveLinkMeta], suffix: &[AdaptiveLinkMeta]) -> u64 {
    total_chain_churn(suffix)
}

pub fn compacted_effective_deadline(
    _prefix: &[AdaptiveLinkMeta],
    suffix: &[AdaptiveLinkMeta],
    base_deadline: u64,
) -> u64 {
    effective_deadline(suffix, base_deadline)
}

pub fn quorum_certified(cert: &CheckpointAdvanceCert) -> bool {
    cert.quorum_threshold > 0
        && cert.quorum_threshold <= cert.roster_size
        && cert.quorum_threshold.saturating_mul(3) > cert.roster_size.saturating_mul(2)
        && cert.quorum_signatures >= cert.quorum_threshold
}

pub fn checkpoint_advance_policy_from_preset(p: &Policy) -> CheckpointAdvancePolicy {
    CheckpointAdvancePolicy {
        enforce_label_join: p.label_join,
        enforce_chain_authorization: p.owner_approval,
        enforce_joint_consistency: p.sender_metadata,
        enforce_dispersion_lease: p.cumulative_ledger,
        enforce_seq_epoch_freshness: p.latest_epoch,
    }
}

pub fn allow_checkpoint_advance(
    req: &CheckpointAdvanceRequest,
    policy: &CheckpointAdvancePolicy,
) -> CheckpointAdvanceDecision {
    let base_preset = Policy {
        label_join: policy.enforce_label_join,
        owner_approval: policy.enforce_chain_authorization,
        sender_metadata: policy.enforce_joint_consistency,
        cumulative_ledger: policy.enforce_dispersion_lease,
        latest_epoch: policy.enforce_seq_epoch_freshness,
        gate_enabled: true,
        id: "AC17",
    };
    let inner_policy = equivocation_quorum_clock_policy_from_preset(&base_preset);
    let ah_policy = adaptive_horizon_policy_from_preset(&base_preset);

    let probe = allow_equivocation_quorum_clock(&req.ah.ws.inner, &inner_policy);
    let effective_label = probe.effective_label;
    let deny = |code: &'static str| CheckpointAdvanceDecision {
        allow: false,
        code,
        effective_label,
    };

    if req.ah.ws.inner.entries.is_empty() {
        return deny("EMPTY_PROVENANCE_DIGEST");
    }
    if req.ah.ws.inner.relay_hop_count > req.ah.ws.inner.max_relay_hops {
        return deny("RELAY_HOP_LIMIT_EXCEEDED");
    }

    if req.compaction_enabled {
        // 1. Cross-verifier compaction consistency (T17.3, A3)
        if policy.enforce_joint_consistency {
            let certs_ok = match (&req.advance_cert_a, &req.advance_cert_b) {
                (Some(a), Some(b)) => a == b,
                _ => false,
            };
            if !certs_ok || req.prefix_a != req.prefix_b {
                return deny("CROSS_VERIFIER_COMPACTION_DIVERGENCE");
            }
        }

        // 2. Quorum certification & prefix verification authorization (T17.1, A2)
        if policy.enforce_chain_authorization {
            for (cert_opt, pref) in [
                (&req.advance_cert_a, &req.prefix_a),
                (&req.advance_cert_b, &req.prefix_b),
            ] {
                if pref.is_empty() {
                    return deny("EMPTY_COMPACTED_PREFIX");
                }
                let cert = match cert_opt {
                    Some(c) => c,
                    None => return deny("ADVANCE_QUORUM_UNCERTIFIED"),
                };
                if !quorum_certified(cert) {
                    return deny("ADVANCE_QUORUM_UNCERTIFIED");
                }
                if !cert.prefix_verified {
                    return deny("UNVERIFIED_PREFIX_COMPACTION");
                }
            }
        }

        // 3. Prefix adaptive invariants & tamper-evident churn seal (T17.1, A4)
        if policy.enforce_dispersion_lease {
            if req.ah.min_unbonding_floor == 0 {
                return deny("PREFIX_UNBONDING_FLOOR_VIOLATED");
            }
            for (cert_opt, pref) in [
                (&req.advance_cert_a, &req.prefix_a),
                (&req.advance_cert_b, &req.prefix_b),
            ] {
                for link in pref {
                    if link.unbonding_horizon < req.ah.min_unbonding_floor {
                        return deny("PREFIX_UNBONDING_FLOOR_VIOLATED");
                    }
                }
                for link in pref {
                    if link.link_churn > req.ah.max_link_churn {
                        return deny("PREFIX_LINK_CHURN_LIMIT_EXCEEDED");
                    }
                }
                let pref_churn = total_chain_churn(pref);
                if pref_churn > req.ah.max_total_churn {
                    return deny("PREFIX_CHURN_BUDGET_EXCEEDED");
                }
                match cert_opt {
                    Some(cert) if cert.sealed_prefix_churn == pref_churn => {}
                    _ => return deny("TAMPERED_COMPACTION_CERT"),
                }
            }
        }

        // 4. Monotonic epoch advance & retired-key seal (T17.1, A5)
        if policy.enforce_seq_epoch_freshness {
            let cp_a_epoch = req.ah.ws.checkpoint_a.epoch;
            let cp_b_epoch = req.ah.ws.checkpoint_b.epoch;
            for (cert_opt, pref, cp_epoch) in [
                (&req.advance_cert_a, &req.prefix_a, cp_a_epoch),
                (&req.advance_cert_b, &req.prefix_b, cp_b_epoch),
            ] {
                let cert = match cert_opt {
                    Some(c) => c,
                    None => return deny("CHECKPOINT_EPOCH_ROLLBACK_OR_MISMATCH"),
                };
                if cert.old_checkpoint_epoch != req.prior_anchor_epoch
                    || cert.new_checkpoint_epoch <= cert.old_checkpoint_epoch
                    || cert.new_checkpoint_epoch != cp_epoch
                {
                    return deny("CHECKPOINT_EPOCH_ROLLBACK_OR_MISMATCH");
                }
                if cert.certified_at_epoch < cert.new_checkpoint_epoch
                    || cert.certified_at_epoch > req.ah.ws.current_epoch
                {
                    return deny("STALE_OR_FUTURE_ADVANCE_CERT");
                }
                for link in pref {
                    if cert.certified_at_epoch > link_deadline(link) {
                        return deny("PREFIX_SEAL_POSTERIOR_CORRUPTION");
                    }
                }
            }
        }
    }

    // 5. Delegate compacted suffix to AC-16 adaptive horizon gate
    let ah_res = allow_adaptive_horizon(&req.ah, &ah_policy);
    if ah_res.allow {
        CheckpointAdvanceDecision {
            allow: true,
            code: "ALLOW_VERIFIED_CHECKPOINT_ADVANCE_COMPACTION",
            effective_label: ah_res.effective_label,
        }
    } else {
        CheckpointAdvanceDecision {
            allow: false,
            code: ah_res.code,
            effective_label: ah_res.effective_label,
        }
    }
}

fn json_u64(v: Option<&Json>, default: u64) -> u64 {
    v.and_then(|x| x.as_f64())
        .map(|n| if n.is_finite() && n >= 0.0 { n as u64 } else { 0 })
        .unwrap_or(default)
}

fn parse_cert(v: Option<&Json>) -> Option<CheckpointAdvanceCert> {
    let obj = v?;
    if matches!(obj, Json::Null) {
        return None;
    }
    Some(CheckpointAdvanceCert {
        old_checkpoint_epoch: json_u64(obj.get("oldCheckpointEpoch"), 0),
        new_checkpoint_epoch: json_u64(obj.get("newCheckpointEpoch"), 0),
        certified_at_epoch: json_u64(obj.get("certifiedAtEpoch"), 0),
        quorum_signatures: json_u64(obj.get("quorumSignatures"), 0),
        quorum_threshold: json_u64(obj.get("quorumThreshold"), 0),
        roster_size: json_u64(obj.get("rosterSize"), 0),
        prefix_verified: obj
            .get("prefixVerified")
            .and_then(|x| x.as_bool())
            .unwrap_or(false),
        sealed_prefix_churn: json_u64(obj.get("sealedPrefixChurn"), 0),
        prefix_digest_hash: json_u64(obj.get("prefixDigestHash"), 0),
        compacted_anchor_hash: json_u64(obj.get("compactedAnchorHash"), 0),
    })
}

fn parse_prefix(v: Option<&Json>) -> Vec<AdaptiveLinkMeta> {
    v.and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .map(|l| AdaptiveLinkMeta {
                    from_epoch: json_u64(l.get("fromEpoch"), 0),
                    unbonding_horizon: json_u64(l.get("unbondingHorizon"), 0),
                    link_churn: json_u64(l.get("linkChurn"), 0),
                })
                .collect()
        })
        .unwrap_or_default()
}

pub fn request_from_json(v: &Json) -> CheckpointAdvanceRequest {
    let ah = ah_request_from_json(v);
    let compaction_enabled = v
        .get("compactionEnabled")
        .and_then(|x| x.as_bool())
        .unwrap_or(true);
    let prior_anchor_epoch = json_u64(v.get("priorAnchorEpoch"), 0);
    let advance_cert_a = parse_cert(v.get("advanceCertA"));
    let advance_cert_b = if v.get("advanceCertB").is_some() {
        parse_cert(v.get("advanceCertB"))
    } else {
        advance_cert_a.clone()
    };
    let prefix_a = parse_prefix(v.get("prefixA"));
    let prefix_b = if v.get("prefixB").is_some() {
        parse_prefix(v.get("prefixB"))
    } else {
        prefix_a.clone()
    };
    CheckpointAdvanceRequest {
        ah,
        compaction_enabled,
        prior_anchor_epoch,
        advance_cert_a,
        advance_cert_b,
        prefix_a,
        prefix_b,
    }
}
