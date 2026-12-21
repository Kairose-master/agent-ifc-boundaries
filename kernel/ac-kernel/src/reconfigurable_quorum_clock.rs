//! AC-13 / H-39 Dynamic Signer-Set Reconfiguration & Epoch-Transition
//! Key-Rotation Soundness in Equivocation-Resistant Quorum Clocks.
//!
//! Single-semantics implementation matching Lean 4 (lean/AC/ReconfigurableQuorumClock.lean,
//! T13.1-T13.3) and Node.js agent-message-lab/enforcement/reconfigurable-quorum-clock.mjs.
//! Remains strictly memory-safe with zero external deps.

use crate::equivocation_quorum_clock::{
    allow_equivocation_quorum_clock, equivocation_quorum_clock_policy_from_preset,
    request_from_json as equiv_request_from_json, EquivocationQuorumClockRequest, SignedSample,
};
use crate::json::Json;
use crate::{Level, Policy};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandoffCert {
    pub from_epoch: u64,
    pub to_epoch: u64,
    pub anchor_roster: Vec<String>,
    pub f_old: u64,
    pub new_roster: Vec<String>,
    pub f_new: u64,
    pub revoked: Vec<String>,
    pub old_quorum_sigs: Vec<String>,
    pub new_quorum_sigs: Vec<String>,
    pub old_sigs_valid: bool,
    pub new_sigs_valid: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevocationEvidence {
    pub signer: String,
    pub a: SignedSample,
    pub b: SignedSample,
}

pub fn canonical_roster(r: &[String]) -> Vec<String> {
    let mut v = r.to_vec();
    v.sort();
    v
}

pub fn roster_eq(a: &[String], b: &[String]) -> bool {
    canonical_roster(a) == canonical_roster(b)
}

pub fn nodup_roster(r: &[String]) -> bool {
    for (i, s) in r.iter().enumerate() {
        if r[..i].iter().any(|t| t == s) {
            return false;
        }
    }
    true
}

pub fn subset_of(xs: &[String], ys: &[String]) -> bool {
    xs.iter().all(|x| ys.contains(x))
}

pub fn disjoint_from(xs: &[String], ys: &[String]) -> bool {
    xs.iter().all(|x| !ys.contains(x))
}

pub fn strict_majority(k: usize, n: usize) -> bool {
    2 * (k as u128) > n as u128
}

pub fn old_quorum_authorized(anchor: &[String], revoked: &[String], sigs: &[String], f_old: u64) -> bool {
    nodup_roster(sigs)
        && subset_of(sigs, anchor)
        && disjoint_from(sigs, revoked)
        && strict_majority(sigs.len(), anchor.len())
        && (sigs.len() as u128) >= 2 * (f_old as u128) + 1
}

pub fn new_quorum_endorsed(new_roster: &[String], revoked: &[String], sigs: &[String], f_new: u64) -> bool {
    nodup_roster(sigs)
        && subset_of(sigs, new_roster)
        && disjoint_from(sigs, revoked)
        && strict_majority(sigs.len(), new_roster.len())
        && (sigs.len() as u128) >= 2 * (f_new as u128) + 1
}

fn equivocation_pair(s1: &SignedSample, s2: &SignedSample) -> bool {
    s1.signer_id == s2.signer_id && s1.seq == s2.seq && s1.epoch == s2.epoch && s1.timestamp != s2.timestamp
}

pub fn evidence_justified(ev: &[RevocationEvidence], revoked: &[String]) -> bool {
    revoked.iter().all(|r| {
        ev.iter().any(|e| {
            e.signer == *r
                && e.a.signer_id == *r
                && e.b.signer_id == *r
                && e.a.sig_valid
                && e.b.sig_valid
                && equivocation_pair(&e.a, &e.b)
        })
    })
}

pub fn cert_well_formed(anchor_epoch: u64, anchor: &[String], f_old: u64, c: &HandoffCert) -> bool {
    c.from_epoch == anchor_epoch
        && c.to_epoch == anchor_epoch.wrapping_add(1)
        && roster_eq(&c.anchor_roster, anchor)
        && c.f_old == f_old
        && nodup_roster(anchor)
        && (anchor.len() as u128) >= 3 * (f_old as u128) + 1
        && nodup_roster(&c.new_roster)
        && (c.new_roster.len() as u128) >= 3 * (c.f_new as u128) + 1
        && nodup_roster(&c.revoked)
        && subset_of(&c.revoked, anchor)
}

/// Returns None if the handoff is valid, otherwise the specific failure code.
pub fn handoff_failure(
    anchor_epoch: u64,
    anchor: &[String],
    f_old: u64,
    ev: &[RevocationEvidence],
    c: &HandoffCert,
) -> Option<&'static str> {
    if c.from_epoch != anchor_epoch || !roster_eq(&c.anchor_roster, anchor) || c.f_old != f_old {
        return Some("EPOCH_ANCHOR_MISMATCH");
    }
    if anchor_epoch == u64::MAX || c.to_epoch != anchor_epoch + 1 {
        return Some("NON_MONOTONIC_EPOCH_TRANSITION");
    }
    if !nodup_roster(anchor)
        || (anchor.len() as u128) < 3 * (f_old as u128) + 1
        || !nodup_roster(&c.new_roster)
        || (c.new_roster.len() as u128) < 3 * (c.f_new as u128) + 1
        || !nodup_roster(&c.revoked)
        || !subset_of(&c.revoked, anchor)
    {
        return Some("MALFORMED_HANDOFF_ROSTER");
    }
    if !c.old_sigs_valid || !c.new_sigs_valid {
        return Some("INVALID_HANDOFF_SIGNATURE");
    }
    if !old_quorum_authorized(anchor, &c.revoked, &c.old_quorum_sigs, f_old) {
        return Some("OLD_QUORUM_AUTHORIZATION_MISSING");
    }
    if !new_quorum_endorsed(&c.new_roster, &c.revoked, &c.new_quorum_sigs, c.f_new) {
        return Some("NEW_QUORUM_ENDORSEMENT_MISSING");
    }
    if !disjoint_from(&c.revoked, &c.new_roster) {
        return Some("REVOKED_SIGNER_IN_NEW_ROSTER");
    }
    if !evidence_justified(ev, &c.revoked) {
        return Some("UNJUSTIFIED_REVOCATION");
    }
    None
}

pub fn handoff_valid(
    anchor_epoch: u64,
    anchor: &[String],
    f_old: u64,
    ev: &[RevocationEvidence],
    c: &HandoffCert,
) -> bool {
    handoff_failure(anchor_epoch, anchor, f_old, ev, c).is_none()
}

pub fn certs_consistent(c1: &HandoffCert, c2: &HandoffCert) -> bool {
    c1.from_epoch == c2.from_epoch
        && c1.to_epoch == c2.to_epoch
        && roster_eq(&c1.anchor_roster, &c2.anchor_roster)
        && c1.f_old == c2.f_old
        && roster_eq(&c1.new_roster, &c2.new_roster)
        && c1.f_new == c2.f_new
        && roster_eq(&c1.revoked, &c2.revoked)
}

pub fn active_member(active_roster: &[String], revoked: &[String], s: &str) -> bool {
    active_roster.iter().any(|x| x == s) && !revoked.iter().any(|x| x == s)
}

pub fn all_active_members(samples: &[SignedSample], active_roster: &[String], revoked: &[String]) -> bool {
    samples.iter().all(|s| active_member(active_roster, revoked, &s.signer_id))
}

pub fn all_bound_to_epoch(samples: &[SignedSample], ep: u64) -> bool {
    samples.iter().all(|s| s.epoch == ep)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReconfigurableQuorumClockRequest {
    pub base: EquivocationQuorumClockRequest,
    pub anchor_epoch: u64,
    pub anchor_roster: Vec<String>,
    pub f_old: u64,
    pub cert_a: HandoffCert,
    pub cert_b: HandoffCert,
    pub evidence: Vec<RevocationEvidence>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReconfigurableQuorumClockPolicy {
    pub enforce_label_join: bool,
    pub enforce_handoff_authorization: bool,
    pub enforce_joint_consistency: bool,
    pub enforce_dispersion_lease: bool,
    pub enforce_seq_epoch_freshness: bool,
}

impl ReconfigurableQuorumClockPolicy {
    pub const FULL: Self = Self {
        enforce_label_join: true,
        enforce_handoff_authorization: true,
        enforce_joint_consistency: true,
        enforce_dispersion_lease: true,
        enforce_seq_epoch_freshness: true,
    };
}

pub fn reconfigurable_quorum_clock_policy_from_preset(preset: &Policy) -> ReconfigurableQuorumClockPolicy {
    ReconfigurableQuorumClockPolicy {
        enforce_label_join: preset.label_join,
        enforce_handoff_authorization: preset.owner_approval,
        enforce_joint_consistency: preset.sender_metadata,
        enforce_dispersion_lease: preset.cumulative_ledger,
        enforce_seq_epoch_freshness: preset.latest_epoch,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReconfigurableQuorumClockDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
}

pub fn allow_reconfigurable_quorum_clock(
    req: &ReconfigurableQuorumClockRequest,
    policy: &ReconfigurableQuorumClockPolicy,
) -> ReconfigurableQuorumClockDecision {
    let base = &req.base;
    let effective_label = if policy.enforce_label_join {
        base.entries.iter().fold(Level::Public, |acc, e| acc.join(e.label))
    } else {
        base.entries.first().map(|e| e.label).unwrap_or(Level::Public)
    };
    let deny = |code: &'static str| ReconfigurableQuorumClockDecision {
        allow: false,
        code,
        effective_label,
    };

    if base.entries.is_empty() {
        return deny("EMPTY_PROVENANCE_DIGEST");
    }
    if base.relay_hop_count > base.max_relay_hops {
        return deny("RELAY_HOP_LIMIT_EXCEEDED");
    }

    if policy.enforce_handoff_authorization {
        if let Some(code) = handoff_failure(req.anchor_epoch, &req.anchor_roster, req.f_old, &req.evidence, &req.cert_a) {
            return deny(code);
        }
        if let Some(code) = handoff_failure(req.anchor_epoch, &req.anchor_roster, req.f_old, &req.evidence, &req.cert_b) {
            return deny(code);
        }
    }

    if policy.enforce_joint_consistency && !certs_consistent(&req.cert_a, &req.cert_b) {
        return deny("SPLIT_BRAIN_HANDOFF_CERTIFICATES");
    }

    if policy.enforce_handoff_authorization {
        let a = &req.cert_a;
        if !all_active_members(&base.verifier_a_samples, &a.new_roster, &a.revoked)
            || !all_active_members(&base.verifier_b_samples, &a.new_roster, &a.revoked)
        {
            return deny("STALE_OR_REVOKED_SIGNER_SAMPLE");
        }
        if !all_bound_to_epoch(&base.verifier_a_samples, a.to_epoch)
            || !all_bound_to_epoch(&base.verifier_b_samples, a.to_epoch)
        {
            return deny("STALE_POST_ROTATION_EPOCH_SAMPLE");
        }
    }

    // Delegate to the AC-12 monitor with the post-rotation fault bound and epoch.
    let mut inner = base.clone();
    inner.byzantine_f = req.cert_a.f_new;
    inner.expected_epoch = req.cert_a.to_epoch;
    let ip = equivocation_quorum_clock_policy_from_preset(&Policy {
        id: "AC-13",
        gate_enabled: true,
        label_join: policy.enforce_label_join,
        owner_approval: policy.enforce_handoff_authorization,
        sender_metadata: policy.enforce_joint_consistency,
        cumulative_ledger: policy.enforce_dispersion_lease,
        latest_epoch: policy.enforce_seq_epoch_freshness,
    });
    let d = allow_equivocation_quorum_clock(&inner, &ip);
    if d.allow {
        ReconfigurableQuorumClockDecision {
            allow: true,
            code: "ALLOW_RECONFIGURED_QUORUM_DIGEST",
            effective_label: d.effective_label,
        }
    } else {
        ReconfigurableQuorumClockDecision {
            allow: false,
            code: d.code,
            effective_label: d.effective_label,
        }
    }
}

fn parse_str_list(v: Option<&Json>) -> Vec<String> {
    let mut out = Vec::new();
    if let Some(arr) = v.and_then(|x| x.as_arr()) {
        for item in arr {
            out.push(item.as_str().unwrap_or("").to_string());
        }
    }
    out
}

fn parse_sample(item: &Json) -> SignedSample {
    SignedSample {
        signer_id: item.get("signerId").and_then(|x| x.as_str()).unwrap_or("").to_string(),
        seq: item.get("seq").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        epoch: item.get("epoch").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        timestamp: item.get("timestamp").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64,
        sig_valid: item.get("sigValid").and_then(|x| x.as_bool()).unwrap_or(false),
    }
}

pub fn cert_from_json(v: Option<&Json>) -> HandoffCert {
    let empty = Json::Null;
    let v = v.unwrap_or(&empty);
    let u = |k: &str| v.get(k).and_then(|x| x.as_f64()).unwrap_or(0.0) as u64;
    HandoffCert {
        from_epoch: u("fromEpoch"),
        to_epoch: u("toEpoch"),
        anchor_roster: parse_str_list(v.get("anchorRoster")),
        f_old: u("fOld"),
        new_roster: parse_str_list(v.get("newRoster")),
        f_new: u("fNew"),
        revoked: parse_str_list(v.get("revoked")),
        old_quorum_sigs: parse_str_list(v.get("oldQuorumSigs")),
        new_quorum_sigs: parse_str_list(v.get("newQuorumSigs")),
        old_sigs_valid: v.get("oldSigsValid").and_then(|x| x.as_bool()).unwrap_or(false),
        new_sigs_valid: v.get("newSigsValid").and_then(|x| x.as_bool()).unwrap_or(false),
    }
}

pub fn request_from_json(v: &Json) -> ReconfigurableQuorumClockRequest {
    let mut evidence = Vec::new();
    if let Some(arr) = v.get("revocationEvidence").and_then(|x| x.as_arr()) {
        for item in arr {
            evidence.push(RevocationEvidence {
                signer: item.get("signer").and_then(|x| x.as_str()).unwrap_or("").to_string(),
                a: item.get("a").map(parse_sample).unwrap_or(SignedSample {
                    signer_id: String::new(),
                    seq: 0,
                    epoch: 0,
                    timestamp: 0,
                    sig_valid: false,
                }),
                b: item.get("b").map(parse_sample).unwrap_or(SignedSample {
                    signer_id: String::new(),
                    seq: 0,
                    epoch: 0,
                    timestamp: 0,
                    sig_valid: false,
                }),
            });
        }
    }
    let u = |k: &str| v.get(k).and_then(|x| x.as_f64()).unwrap_or(0.0) as u64;
    ReconfigurableQuorumClockRequest {
        base: equiv_request_from_json(v),
        anchor_epoch: u("anchorEpoch"),
        anchor_roster: parse_str_list(v.get("anchorRoster")),
        f_old: u("fOld"),
        cert_a: cert_from_json(v.get("handoffCertA")),
        cert_b: cert_from_json(v.get("handoffCertB")),
        evidence,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::equivocation_quorum_clock::SignedSample;

    fn s(i: usize) -> String {
        format!("signer-{i}")
    }
    fn v(ids: &[usize]) -> Vec<String> {
        ids.iter().map(|&i| s(i)).collect()
    }
    fn sample(i: usize, ts: u64, seq: u64, epoch: u64) -> SignedSample {
        SignedSample { signer_id: s(i), seq, epoch, timestamp: ts, sig_valid: true }
    }
    fn clean_cert() -> HandoffCert {
        HandoffCert {
            from_epoch: 3,
            to_epoch: 4,
            anchor_roster: v(&[1, 2, 3, 4]),
            f_old: 1,
            new_roster: v(&[1, 2, 3, 5]),
            f_new: 1,
            revoked: v(&[4]),
            old_quorum_sigs: v(&[1, 2, 3]),
            new_quorum_sigs: v(&[1, 2, 3]),
            old_sigs_valid: true,
            new_sigs_valid: true,
        }
    }
    fn evidence() -> Vec<RevocationEvidence> {
        vec![RevocationEvidence { signer: s(4), a: sample(4, 98, 10, 3), b: sample(4, 10, 10, 3) }]
    }

    #[test]
    fn clean_handoff_is_valid() {
        assert!(handoff_valid(3, &v(&[1, 2, 3, 4]), 1, &evidence(), &clean_cert()));
    }

    #[test]
    fn forged_handoff_without_old_quorum_rejected() {
        let mut c = clean_cert();
        c.new_roster = v(&[4, 6, 7, 8]);
        c.revoked = vec![];
        c.old_quorum_sigs = v(&[4]);
        c.new_quorum_sigs = v(&[4, 6, 7]);
        assert_eq!(handoff_failure(3, &v(&[1, 2, 3, 4]), 1, &[], &c), Some("OLD_QUORUM_AUTHORIZATION_MISSING"));
    }

    #[test]
    fn epoch_rollback_and_skip_rejected() {
        let mut c = clean_cert();
        c.to_epoch = 3;
        assert_eq!(handoff_failure(3, &v(&[1, 2, 3, 4]), 1, &evidence(), &c), Some("NON_MONOTONIC_EPOCH_TRANSITION"));
        c.to_epoch = 5;
        assert_eq!(handoff_failure(3, &v(&[1, 2, 3, 4]), 1, &evidence(), &c), Some("NON_MONOTONIC_EPOCH_TRANSITION"));
    }

    #[test]
    fn canonical_roster_is_permutation_invariant() {
        assert!(roster_eq(&v(&[1, 2, 3, 5]), &v(&[5, 3, 2, 1])));
        assert!(!roster_eq(&v(&[1, 2, 3, 5]), &v(&[1, 2, 3, 6])));
    }

    #[test]
    fn revoked_signer_not_active_and_strict_majority() {
        assert!(!active_member(&v(&[1, 2, 4, 5]), &v(&[4]), &s(4)));
        assert!(active_member(&v(&[1, 2, 3, 5]), &v(&[4]), &s(5)));
        assert!(strict_majority(3, 4));
        assert!(!strict_majority(2, 4));
    }
}
