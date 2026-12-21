//! AC-14 / H-40 Multi-Epoch Chained Handoff Compression & Light-Client
//! Verification of Reconfigurable Quorum Clocks (T14.1-T14.3, AML-014).
//!
//! Single-semantics implementation matching Lean 4 (lean/AC/ChainedHandoffLightClient.lean,
//! T14.1-T14.3) and Node.js agent-message-lab/enforcement/chained-handoff-light-client.mjs.
//! Remains strictly memory-safe with zero external deps.

use crate::equivocation_quorum_clock::{
    allow_equivocation_quorum_clock, equivocation_quorum_clock_policy_from_preset,
    request_from_json as equiv_request_from_json, EquivocationQuorumClockRequest,
};
use crate::json::Json;
use crate::reconfigurable_quorum_clock::{
    all_active_members, all_bound_to_epoch, canonical_roster, disjoint_from, nodup_roster,
    strict_majority,
};
use crate::{Level, Policy};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandoffLink {
    pub from_epoch: u64,
    pub to_epoch: u64,
    pub from_roster_digest: String,
    pub to_roster_digest: String,
    pub from_roster_size: usize,
    pub to_roster_size: usize,
    pub f_old: u64,
    pub f_new: u64,
    pub old_endorser_count: usize,
    pub new_endorser_count: usize,
    pub old_agg_sig_valid: bool,
    pub new_agg_sig_valid: bool,
    pub link_revoked: Vec<String>,
    pub link_revocation_justified: bool,
    pub from_revoked_digest: String,
    pub to_revoked_digest: String,
    pub revoked_signer_included: bool,
    pub equivocating_link: bool,
}

pub fn dedup_roster(r: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for s in r {
        if !out.contains(s) {
            out.push(s.clone());
        }
    }
    out
}

pub fn merge_revoked(acc: &[String], added: &[String]) -> Vec<String> {
    let mut combined = acc.to_vec();
    combined.extend_from_slice(added);
    canonical_roster(&dedup_roster(&combined))
}

pub fn roster_digest(roster: &[String]) -> String {
    format!("roster:{}", canonical_roster(roster).join(","))
}

pub fn revoked_digest(revoked: &[String]) -> String {
    format!("revoked:{}", canonical_roster(&dedup_roster(revoked)).join(","))
}

pub fn link_quorum_valid(count: usize, size: usize, f: u64) -> bool {
    strict_majority(count, size)
        && (count as u128) >= 2 * (f as u128) + 1
        && count <= size
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainVerifyResult {
    pub ok: bool,
    pub code: Option<&'static str>,
    pub accumulated_revoked: Vec<String>,
}

/// Verify a compressed multi-epoch chained handoff proof in O(k) link checks.
#[allow(clippy::too_many_arguments)]
pub fn verify_chained_handoff(
    anchor_epoch: u64,
    anchor_roster_digest: &str,
    anchor_roster_size: usize,
    anchor_f: u64,
    anchor_revoked: &[String],
    target_epoch: u64,
    target_roster: &[String],
    target_f: u64,
    chain: &[HandoffLink],
) -> ChainVerifyResult {
    if chain.is_empty() {
        return ChainVerifyResult {
            ok: false,
            code: Some("EMPTY_HANDOFF_CHAIN"),
            accumulated_revoked: Vec::new(),
        };
    }
    if (anchor_roster_size as u128) < 3 * (anchor_f as u128) + 1 || !nodup_roster(anchor_revoked) {
        return ChainVerifyResult {
            ok: false,
            code: Some("MALFORMED_ANCHOR_STATE"),
            accumulated_revoked: Vec::new(),
        };
    }

    let mut cur_epoch = anchor_epoch;
    let mut cur_digest = anchor_roster_digest.to_string();
    let mut cur_size = anchor_roster_size;
    let mut cur_f = anchor_f;
    let mut acc_revoked = canonical_roster(&dedup_roster(anchor_revoked));

    for (i, l) in chain.iter().enumerate() {
        if i == 0 {
            if l.from_epoch != cur_epoch
                || l.from_roster_digest != cur_digest
                || l.from_roster_size != cur_size
                || l.f_old != cur_f
            {
                return ChainVerifyResult {
                    ok: false,
                    code: Some("ANCHOR_ROSTER_MISMATCH"),
                    accumulated_revoked: acc_revoked,
                };
            }
        } else {
            if l.from_epoch != cur_epoch {
                return ChainVerifyResult {
                    ok: false,
                    code: Some("NON_CONTIGUOUS_EPOCH_CHAIN"),
                    accumulated_revoked: acc_revoked,
                };
            }
            if l.from_roster_digest != cur_digest
                || l.from_roster_size != cur_size
                || l.f_old != cur_f
            {
                return ChainVerifyResult {
                    ok: false,
                    code: Some("BROKEN_ROSTER_DIGEST_CHAIN"),
                    accumulated_revoked: acc_revoked,
                };
            }
        }

        if cur_epoch == u64::MAX || l.to_epoch != cur_epoch + 1 {
            return ChainVerifyResult {
                ok: false,
                code: Some("NON_CONTIGUOUS_EPOCH_CHAIN"),
                accumulated_revoked: acc_revoked,
            };
        }
        if (l.from_roster_size as u128) < 3 * (l.f_old as u128) + 1
            || (l.to_roster_size as u128) < 3 * (l.f_new as u128) + 1
            || !nodup_roster(&l.link_revoked)
        {
            return ChainVerifyResult {
                ok: false,
                code: Some("MALFORMED_HANDOFF_LINK"),
                accumulated_revoked: acc_revoked,
            };
        }
        if l.equivocating_link {
            return ChainVerifyResult {
                ok: false,
                code: Some("EQUIVOCATING_INTERMEDIATE_LINK"),
                accumulated_revoked: acc_revoked,
            };
        }
        if !l.old_agg_sig_valid || !l.new_agg_sig_valid {
            return ChainVerifyResult {
                ok: false,
                code: Some("INVALID_AGGREGATED_LINK_SIGNATURE"),
                accumulated_revoked: acc_revoked,
            };
        }
        if !link_quorum_valid(l.old_endorser_count, l.from_roster_size, l.f_old) {
            return ChainVerifyResult {
                ok: false,
                code: Some("INSUFFICIENT_OLD_QUORUM_ENDORSEMENT"),
                accumulated_revoked: acc_revoked,
            };
        }
        if !link_quorum_valid(l.new_endorser_count, l.to_roster_size, l.f_new) {
            return ChainVerifyResult {
                ok: false,
                code: Some("INSUFFICIENT_NEW_QUORUM_ENDORSEMENT"),
                accumulated_revoked: acc_revoked,
            };
        }
        if !l.link_revoked.is_empty() && !l.link_revocation_justified {
            return ChainVerifyResult {
                ok: false,
                code: Some("UNJUSTIFIED_LINK_REVOCATION"),
                accumulated_revoked: acc_revoked,
            };
        }

        let expected_from_rev = revoked_digest(&acc_revoked);
        let next_revoked = merge_revoked(&acc_revoked, &l.link_revoked);
        let expected_to_rev = revoked_digest(&next_revoked);
        if l.from_revoked_digest != expected_from_rev || l.to_revoked_digest != expected_to_rev {
            return ChainVerifyResult {
                ok: false,
                code: Some("BROKEN_REVOCATION_DIGEST_CHAIN"),
                accumulated_revoked: acc_revoked,
            };
        }
        if l.revoked_signer_included {
            return ChainVerifyResult {
                ok: false,
                code: Some("REVOKED_SIGNER_IN_COMPRESSED_LINK"),
                accumulated_revoked: acc_revoked,
            };
        }

        cur_epoch = l.to_epoch;
        cur_digest = l.to_roster_digest.clone();
        cur_size = l.to_roster_size;
        cur_f = l.f_new;
        acc_revoked = next_revoked;
    }

    if cur_epoch != target_epoch {
        return ChainVerifyResult {
            ok: false,
            code: Some("TARGET_EPOCH_MISMATCH"),
            accumulated_revoked: acc_revoked,
        };
    }
    if !nodup_roster(target_roster)
        || target_roster.len() != cur_size
        || roster_digest(target_roster) != cur_digest
        || target_f != cur_f
    {
        return ChainVerifyResult {
            ok: false,
            code: Some("TARGET_ROSTER_DIGEST_MISMATCH"),
            accumulated_revoked: acc_revoked,
        };
    }
    if !disjoint_from(&acc_revoked, target_roster) {
        return ChainVerifyResult {
            ok: false,
            code: Some("REVOKED_SIGNER_IN_TARGET_ROSTER"),
            accumulated_revoked: acc_revoked,
        };
    }

    ChainVerifyResult {
        ok: true,
        code: None,
        accumulated_revoked: acc_revoked,
    }
}

pub fn link_consistent(a: &HandoffLink, b: &HandoffLink) -> bool {
    a.from_epoch == b.from_epoch
        && a.to_epoch == b.to_epoch
        && a.from_roster_digest == b.from_roster_digest
        && a.to_roster_digest == b.to_roster_digest
        && a.from_roster_size == b.from_roster_size
        && a.to_roster_size == b.to_roster_size
        && a.f_old == b.f_old
        && a.f_new == b.f_new
        && a.from_revoked_digest == b.from_revoked_digest
        && a.to_revoked_digest == b.to_revoked_digest
        && canonical_roster(&a.link_revoked) == canonical_roster(&b.link_revoked)
}

pub fn chains_consistent(a: &[HandoffLink], b: &[HandoffLink]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| link_consistent(x, y))
}

/// Naive light-client baseline (T14.1): trusts a non-empty chain if its last
/// link has new_agg_sig_valid && new_endorser_count >= 1.
pub fn naive_light_client_accepted(chain: &[HandoffLink]) -> bool {
    match chain.last() {
        None => false,
        Some(last) => last.new_agg_sig_valid && last.new_endorser_count >= 1,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainedHandoffLightClientPolicy {
    pub enforce_label_join: bool,
    pub enforce_chain_authorization: bool,
    pub enforce_joint_consistency: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

impl ChainedHandoffLightClientPolicy {
    pub const FULL: Self = Self {
        enforce_label_join: true,
        enforce_chain_authorization: true,
        enforce_joint_consistency: true,
        enforce_dispersion_lease: true,
        enforce_seq_epoch_freshness: true,
    };
}

pub fn chained_handoff_light_client_policy_from_preset(p: &Policy) -> ChainedHandoffLightClientPolicy {
    ChainedHandoffLightClientPolicy {
        enforce_label_join: p.label_join,
        enforce_chain_authorization: p.owner_approval,
        enforce_joint_consistency: p.sender_metadata,
        enforce_dispersion_lease: p.cumulative_ledger,
        enforce_seq_epoch_freshness: p.latest_epoch,
    }
}

#[derive(Clone, Debug)]
pub struct ChainedHandoffLightClientRequest {
    pub inner: EquivocationQuorumClockRequest,
    pub anchor_epoch: u64,
    pub anchor_roster_digest: String,
    pub anchor_roster_size: usize,
    pub anchor_f: u64,
    pub anchor_revoked: Vec<String>,
    pub target_epoch: u64,
    pub target_roster: Vec<String>,
    pub target_f: u64,
    pub chain_a: Vec<HandoffLink>,
    pub chain_b: Vec<HandoffLink>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainedHandoffLightClientDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn allow_chained_handoff_light_client(
    req: &ChainedHandoffLightClientRequest,
    policy: &ChainedHandoffLightClientPolicy,
) -> ChainedHandoffLightClientDecision {
    let inner_policy = equivocation_quorum_clock_policy_from_preset(&Policy {
        id: "AC-14",
        gate_enabled: true,
        label_join: policy.enforce_label_join,
        owner_approval: policy.enforce_chain_authorization,
        sender_metadata: policy.enforce_joint_consistency,
        cumulative_ledger: policy.enforce_dispersion_lease,
        latest_epoch: policy.enforce_seq_epoch_freshness,
    });

    let probe = allow_equivocation_quorum_clock(&req.inner, &inner_policy);
    let effective_label = probe.effective_label;
    let deny = |code: &'static str| ChainedHandoffLightClientDecision {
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

    let mut acc_revoked = canonical_roster(&dedup_roster(&req.anchor_revoked));

    if policy.enforce_chain_authorization {
        let res_a = verify_chained_handoff(
            req.anchor_epoch,
            &req.anchor_roster_digest,
            req.anchor_roster_size,
            req.anchor_f,
            &req.anchor_revoked,
            req.target_epoch,
            &req.target_roster,
            req.target_f,
            &req.chain_a,
        );
        if !res_a.ok {
            return deny(res_a.code.unwrap_or("ANCHOR_ROSTER_MISMATCH"));
        }
        let res_b = verify_chained_handoff(
            req.anchor_epoch,
            &req.anchor_roster_digest,
            req.anchor_roster_size,
            req.anchor_f,
            &req.anchor_revoked,
            req.target_epoch,
            &req.target_roster,
            req.target_f,
            &req.chain_b,
        );
        if !res_b.ok {
            return deny(res_b.code.unwrap_or("ANCHOR_ROSTER_MISMATCH"));
        }
        acc_revoked = res_a.accumulated_revoked;
    }

    if policy.enforce_joint_consistency && !chains_consistent(&req.chain_a, &req.chain_b) {
        return deny("CROSS_VERIFIER_CHAIN_DIVERGENCE");
    }

    if policy.enforce_chain_authorization {
        if !all_active_members(&req.inner.verifier_a_samples, &req.target_roster, &acc_revoked)
            || !all_active_members(&req.inner.verifier_b_samples, &req.target_roster, &acc_revoked)
        {
            return deny("STALE_OR_REVOKED_TARGET_SIGNER");
        }
        if !all_bound_to_epoch(&req.inner.verifier_a_samples, req.target_epoch)
            || !all_bound_to_epoch(&req.inner.verifier_b_samples, req.target_epoch)
        {
            return deny("STALE_TARGET_EPOCH_SAMPLE");
        }
    }

    let mut delegated = req.inner.clone();
    delegated.byzantine_f = req.target_f;
    delegated.expected_epoch = req.target_epoch;
    let inner = allow_equivocation_quorum_clock(&delegated, &inner_policy);
    if inner.allow {
        ChainedHandoffLightClientDecision {
            allow: true,
            code: "ALLOW_LIGHT_CLIENT_CHAINED_DIGEST",
            effective_label: inner.effective_label,
        }
    } else {
        ChainedHandoffLightClientDecision {
            allow: false,
            code: inner.code,
            effective_label: inner.effective_label,
        }
    }
}

fn str_list(v: Option<&Json>) -> Vec<String> {
    v.and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .map(|x| x.as_str().unwrap_or("").to_string())
                .collect()
        })
        .unwrap_or_default()
}

fn link_from_json(v: &Json) -> HandoffLink {
    HandoffLink {
        from_epoch: v.get("fromEpoch").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        to_epoch: v.get("toEpoch").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        from_roster_digest: v.get("fromRosterDigest").and_then(|x| x.as_str()).unwrap_or("").to_string(),
        to_roster_digest: v.get("toRosterDigest").and_then(|x| x.as_str()).unwrap_or("").to_string(),
        from_roster_size: v.get("fromRosterSize").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0) as usize,
        to_roster_size: v.get("toRosterSize").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0) as usize,
        f_old: v.get("fOld").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        f_new: v.get("fNew").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        old_endorser_count: v.get("oldEndorserCount").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0) as usize,
        new_endorser_count: v.get("newEndorserCount").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0) as usize,
        old_agg_sig_valid: v.get("oldAggSigValid").and_then(|x| x.as_bool()).unwrap_or(false),
        new_agg_sig_valid: v.get("newAggSigValid").and_then(|x| x.as_bool()).unwrap_or(false),
        link_revoked: str_list(v.get("linkRevoked")),
        link_revocation_justified: v.get("linkRevocationJustified").and_then(|x| x.as_bool()).unwrap_or(true),
        from_revoked_digest: v.get("fromRevokedDigest").and_then(|x| x.as_str()).unwrap_or("").to_string(),
        to_revoked_digest: v.get("toRevokedDigest").and_then(|x| x.as_str()).unwrap_or("").to_string(),
        revoked_signer_included: v.get("revokedSignerIncluded").and_then(|x| x.as_bool()).unwrap_or(false),
        equivocating_link: v.get("equivocatingLink").and_then(|x| x.as_bool()).unwrap_or(false),
    }
}

fn links_from_json(v: Option<&Json>) -> Vec<HandoffLink> {
    v.and_then(|x| x.as_arr())
        .map(|arr| arr.iter().map(link_from_json).collect())
        .unwrap_or_default()
}

pub fn request_from_json(v: &Json) -> ChainedHandoffLightClientRequest {
    ChainedHandoffLightClientRequest {
        inner: equiv_request_from_json(v),
        anchor_epoch: v.get("anchorEpoch").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        anchor_roster_digest: v.get("anchorRosterDigest").and_then(|x| x.as_str()).unwrap_or("").to_string(),
        anchor_roster_size: v.get("anchorRosterSize").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0) as usize,
        anchor_f: v.get("anchorF").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        anchor_revoked: str_list(v.get("anchorRevoked")),
        target_epoch: v.get("targetEpoch").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        target_roster: str_list(v.get("targetRoster")),
        target_f: v.get("targetF").and_then(|x| x.as_f64()).map(|n| n as u64).unwrap_or(0),
        chain_a: links_from_json(v.get("chainA")),
        chain_b: links_from_json(v.get("chainB")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_link(
        from_epoch: u64,
        to_epoch: u64,
        from_r: &[String],
        to_r: &[String],
        acc_rev: &[String],
        link_rev: &[String],
    ) -> HandoffLink {
        let next_rev = merge_revoked(acc_rev, link_rev);
        HandoffLink {
            from_epoch,
            to_epoch,
            from_roster_digest: roster_digest(from_r),
            to_roster_digest: roster_digest(to_r),
            from_roster_size: from_r.len(),
            to_roster_size: to_r.len(),
            f_old: 1,
            f_new: 1,
            old_endorser_count: 3,
            new_endorser_count: 3,
            old_agg_sig_valid: true,
            new_agg_sig_valid: true,
            link_revoked: link_rev.to_vec(),
            link_revocation_justified: true,
            from_revoked_digest: revoked_digest(acc_rev),
            to_revoked_digest: revoked_digest(&next_rev),
            revoked_signer_included: false,
            equivocating_link: false,
        }
    }

    #[test]
    fn clean_3hop_chain_verifies() {
        let r0: Vec<String> = (1..=4).map(|i| format!("signer-{i}")).collect();
        let r1 = vec!["signer-1".into(), "signer-2".into(), "signer-3".into(), "signer-5".into()];
        let r2 = vec!["signer-1".into(), "signer-2".into(), "signer-5".into(), "signer-6".into()];
        let r3 = vec!["signer-1".into(), "signer-5".into(), "signer-6".into(), "signer-7".into()];
        let l0 = mk_link(3, 4, &r0, &r1, &[], &["signer-4".into()]);
        let l1 = mk_link(4, 5, &r1, &r2, &["signer-4".into()], &["signer-3".into()]);
        let l2 = mk_link(5, 6, &r2, &r3, &["signer-3".into(), "signer-4".into()], &[]);
        let res = verify_chained_handoff(3, &roster_digest(&r0), 4, 1, &[], 6, &r3, 1, &[l0, l1, l2]);
        assert!(res.ok);
        assert_eq!(res.accumulated_revoked, vec!["signer-3".to_string(), "signer-4".to_string()]);
    }

    #[test]
    fn anchor_mismatch_and_naive_accept() {
        let r0: Vec<String> = (1..=4).map(|i| format!("signer-{i}")).collect();
        let r1 = vec!["signer-1".into(), "signer-2".into(), "signer-3".into(), "signer-5".into()];
        let l0 = mk_link(3, 4, &r0, &r1, &[], &["signer-4".into()]);
        assert!(naive_light_client_accepted(std::slice::from_ref(&l0)));
        let res = verify_chained_handoff(3, "roster:spoofed", 4, 1, &[], 4, &r1, 1, &[l0]);
        assert!(!res.ok);
        assert_eq!(res.code, Some("ANCHOR_ROSTER_MISMATCH"));
    }

    #[test]
    fn epoch_skip_and_broken_digest_rejected() {
        let r0: Vec<String> = (1..=4).map(|i| format!("signer-{i}")).collect();
        let r1 = vec!["signer-1".into(), "signer-2".into(), "signer-3".into(), "signer-5".into()];
        let r2 = vec!["signer-1".into(), "signer-2".into(), "signer-5".into(), "signer-6".into()];
        let mut l0 = mk_link(3, 5, &r0, &r1, &[], &[]);
        let res_skip = verify_chained_handoff(3, &roster_digest(&r0), 4, 1, &[], 5, &r1, 1, &[l0.clone()]);
        assert_eq!(res_skip.code, Some("NON_CONTIGUOUS_EPOCH_CHAIN"));

        l0.to_epoch = 4;
        let mut l1 = mk_link(4, 5, &r1, &r2, &[], &[]);
        l1.from_roster_digest = "roster:broken".into();
        let res_brk = verify_chained_handoff(3, &roster_digest(&r0), 4, 1, &[], 5, &r2, 1, &[l0, l1]);
        assert_eq!(res_brk.code, Some("BROKEN_ROSTER_DIGEST_CHAIN"));
    }

    #[test]
    fn revoked_resurrection_rejected() {
        let r0: Vec<String> = (1..=4).map(|i| format!("signer-{i}")).collect();
        let r1 = vec!["signer-1".into(), "signer-2".into(), "signer-3".into(), "signer-5".into()];
        let r2 = vec!["signer-1".into(), "signer-4".into(), "signer-5".into(), "signer-6".into()];
        let l0 = mk_link(3, 4, &r0, &r1, &[], &["signer-4".into()]);
        let l1 = mk_link(4, 5, &r1, &r2, &["signer-4".into()], &[]);
        let res = verify_chained_handoff(3, &roster_digest(&r0), 4, 1, &[], 5, &r2, 1, &[l0, l1]);
        assert_eq!(res.code, Some("REVOKED_SIGNER_IN_TARGET_ROSTER"));
    }

    #[test]
    fn chains_consistent_symmetric() {
        let r0: Vec<String> = (1..=4).map(|i| format!("signer-{i}")).collect();
        let r1 = vec!["signer-1".into(), "signer-2".into(), "signer-3".into(), "signer-5".into()];
        let l0 = mk_link(3, 4, &r0, &r1, &[], &["signer-4".into()]);
        let mut l0b = l0.clone();
        l0b.to_roster_digest = "roster:other".into();
        assert!(chains_consistent(&[l0.clone()], &[l0.clone()]));
        assert!(!chains_consistent(&[l0.clone()], &[l0b.clone()]));
        assert!(!chains_consistent(&[l0b], &[l0]));
    }
}
