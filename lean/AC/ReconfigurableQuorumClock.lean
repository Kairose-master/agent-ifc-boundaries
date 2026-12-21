/-
  AC.ReconfigurableQuorumClock — Dynamic Signer-Set Reconfiguration &
  Epoch-Transition Key-Rotation Soundness in Equivocation-Resistant Quorum Clocks
  (H-39, AC-13).

  Extends AC.EquivocationQuorumClock (H-34, AC-12) from a fixed quorum membership
  to dynamic signer-set reconfiguration across the epoch transition e -> e+1.
  A joint handoff certificate binds (fromEpoch, toEpoch, anchorRoster, fOld,
  newRoster, fNew, revoked) to an old-quorum authorization and a new-quorum
  endorsement. Revocations are backed by equivocation evidence. Post-rotation
  samples must come from active (non-revoked) e+1 roster members.

  Theorems:
    T13.1 — Joint Quorum-Handoff Soundness & Post-Rotation Forgery Impossibility.
    T13.2 — Cross-Verifier Epoch-Transition Roster & Median Agreement.
    T13.3 — Epoch-Reconfigured Lease Noninterference, Clean Completeness & Locality.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.EquivocationQuorumClock

namespace AC.ReconfigurableQuorumClock

open AC
open AC.FederatedEpoch
open AC.GossipEclipse
open AC.ClockSkewLease
open AC.ByzantineQuorumClock
open AC.EquivocationQuorumClock

abbrev Roster := List SignerId

structure HandoffCert where
  fromEpoch     : Nat
  toEpoch       : Nat
  anchorRoster  : Roster
  fOld          : Nat
  newRoster     : Roster
  fNew          : Nat
  revoked       : List SignerId
  oldQuorumSigs : List SignerId
  newQuorumSigs : List SignerId
  oldSigsValid  : Bool
  newSigsValid  : Bool
deriving DecidableEq, Repr

structure RevocationEvidence where
  signer : SignerId
  a      : SignedSample
  b      : SignedSample
deriving DecidableEq, Repr

structure ReconfigInput where
  anchorEpoch  : Nat
  anchorRoster : Roster
  fOld         : Nat
  certA        : HandoffCert
  certB        : HandoffCert
  evidence     : List RevocationEvidence
deriving Repr

def canonicalRoster (r : Roster) : Roster := insertionSort r

def rosterEq (a b : Roster) : Bool := decide (canonicalRoster a = canonicalRoster b)

def nodupRoster (r : Roster) : Bool := decide r.Nodup

def subsetOf (xs ys : List SignerId) : Bool := xs.all (fun x => ys.contains x)

def disjointFrom (xs ys : List SignerId) : Bool := xs.all (fun x => !ys.contains x)

def strictMajority (k n : Nat) : Bool := decide (2 * k > n)

/-- Old-quorum authorization: distinct anchor members that are not revoked,
    a strict majority of the anchor roster and at least 2*fOld+1. -/
def oldQuorumAuthorized (anchor revoked sigs : List SignerId) (fOld : Nat) : Bool :=
  nodupRoster sigs &&
  subsetOf sigs anchor &&
  disjointFrom sigs revoked &&
  strictMajority sigs.length anchor.length &&
  decide (sigs.length ≥ 2 * fOld + 1)

/-- New-quorum endorsement: distinct active new-roster members, a strict majority
    of the new roster and at least 2*fNew+1. -/
def newQuorumEndorsed (newRoster revoked sigs : List SignerId) (fNew : Nat) : Bool :=
  nodupRoster sigs &&
  subsetOf sigs newRoster &&
  disjointFrom sigs revoked &&
  strictMajority sigs.length newRoster.length &&
  decide (sigs.length ≥ 2 * fNew + 1)

/-- Every revoked signer must be backed by equivocation evidence: two valid
    conflicting samples by that signer for the same (seq, epoch). -/
def evidenceJustified (ev : List RevocationEvidence) (revoked : List SignerId) : Bool :=
  revoked.all (fun r => ev.any (fun e =>
    decide (e.signer = r) && decide (e.a.signer = r) && decide (e.b.signer = r) &&
    e.a.sigValid && e.b.sigValid && equivocationPair e.a e.b))

def certWellFormed (anchorEpoch : Nat) (anchor : Roster) (fOld : Nat) (c : HandoffCert) : Bool :=
  decide (c.fromEpoch = anchorEpoch) &&
  decide (c.toEpoch = anchorEpoch + 1) &&
  rosterEq c.anchorRoster anchor &&
  decide (c.fOld = fOld) &&
  nodupRoster anchor &&
  decide (anchor.length ≥ 3 * fOld + 1) &&
  nodupRoster c.newRoster &&
  decide (c.newRoster.length ≥ 3 * c.fNew + 1) &&
  nodupRoster c.revoked &&
  subsetOf c.revoked anchor

def handoffValid (anchorEpoch : Nat) (anchor : Roster) (fOld : Nat)
    (ev : List RevocationEvidence) (c : HandoffCert) : Bool :=
  certWellFormed anchorEpoch anchor fOld c &&
  c.oldSigsValid &&
  c.newSigsValid &&
  oldQuorumAuthorized anchor c.revoked c.oldQuorumSigs fOld &&
  newQuorumEndorsed c.newRoster c.revoked c.newQuorumSigs c.fNew &&
  disjointFrom c.revoked c.newRoster &&
  evidenceJustified ev c.revoked

/-- Handoff binding tuple: every field of the certificate that determines the
    transition, with rosters canonicalized. -/
abbrev HandoffTuple := Nat × Nat × Roster × Nat × Roster × Nat × Roster

def handoffTuple (c : HandoffCert) : HandoffTuple :=
  (c.fromEpoch, c.toEpoch, canonicalRoster c.anchorRoster, c.fOld,
   canonicalRoster c.newRoster, c.fNew, canonicalRoster c.revoked)

def certsConsistent (c1 c2 : HandoffCert) : Bool :=
  handoffTuple c1 == handoffTuple c2

def activeMember (activeRoster revoked : List SignerId) (s : SignerId) : Bool :=
  activeRoster.contains s && !revoked.contains s

def allActiveMembers (samples : List SignedSample) (activeRoster revoked : List SignerId) : Bool :=
  samples.all (fun s => activeMember activeRoster revoked s.signer)

def allBoundToEpoch (samples : List SignedSample) (ep : Nat) : Bool :=
  samples.all (fun s => decide (s.epoch = ep))

/-! ### Roster Lemmas -/

theorem canonicalRoster_perm (r : Roster) : (canonicalRoster r).Perm r :=
  insertionSort_perm r

theorem rosterEq_refl (r : Roster) : rosterEq r r = true := by
  simp [rosterEq]

theorem rosterEq_eq {a b : Roster} (h : rosterEq a b = true) :
    canonicalRoster a = canonicalRoster b :=
  of_decide_eq_true h

theorem canonicalRoster_nodup {r : Roster} (h : nodupRoster r = true) :
    (canonicalRoster r).Nodup :=
  (canonicalRoster_perm r).nodup_iff.mpr (of_decide_eq_true h)

theorem mem_of_subsetOf {xs ys : List SignerId} (h : subsetOf xs ys = true) :
    ∀ x ∈ xs, x ∈ ys := by
  intro x hx
  have := (List.all_eq_true.mp h) x hx
  exact List.contains_iff_mem.mp this

theorem not_mem_of_disjointFrom {xs ys : List SignerId} (h : disjointFrom xs ys = true) :
    ∀ x ∈ xs, x ∉ ys := by
  intro x hx hm
  have := (List.all_eq_true.mp h) x hx
  simp [hm] at this

/-- Two strict-majority subsets of a duplicate-free universe intersect. -/
theorem majority_intersect {a b u : List SignerId}
    (ha : a.Nodup) (hb : b.Nodup) (_hu : u.Nodup)
    (hsa : ∀ x ∈ a, x ∈ u) (hsb : ∀ x ∈ b, x ∈ u)
    (hma : 2 * a.length > u.length) (hmb : 2 * b.length > u.length) :
    ∃ x, x ∈ a ∧ x ∈ b := by
  apply Classical.byContradiction; intro hcon
  have hdisj : ∀ x ∈ a, x ∉ b := by
    intro x hxa hxb
    exact hcon ⟨x, hxa, hxb⟩
  have hnd : (a ++ b).Nodup := List.nodup_append.mpr ⟨ha, hb, fun x hx y hy => by
    rintro rfl; exact hdisj x hx hy⟩
  have hsub : a ++ b ⊆ u := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hsa x h
    · exact hsb x h
  have hlen := hnd.length_le_of_subset hsub
  simp only [List.length_append] at hlen
  omega

/-! ### Naive Reconfiguration Baseline (new-quorum-only, no old-quorum authorization) -/

/-- Naive baseline: trusts whatever epoch a presented certificate claims and only
    checks the new-quorum endorsement signature flag; ignores old-quorum
    authorization, revocation exclusion, monotonic epoch anchoring, and
    post-rotation roster membership. -/
def naiveHandoffAccepted (c : HandoffCert) : Bool :=
  c.newSigsValid && decide (c.newQuorumSigs.length ≥ 1)

def allowNaiveReconfig
    (inp : ReconfigInput) (samples : List SignedSample)
    (f nowTick deltaMax maxSkew wmLeaseTtl hbTtl : Nat) : Bool :=
  naiveHandoffAccepted inp.certA &&
  allowSingleVerifierB2 samples f nowTick deltaMax maxSkew wmLeaseTtl hbTtl

/-! ### Full B3 AC-13 Reference Monitor -/

def allowReconfigQuorumClock
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark)
    (hb : QuorumHeartbeat)
    (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy)
    (d : Digest) : Bool :=
  handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certA &&
  handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certB &&
  certsConsistent inp.certA inp.certB &&
  allActiveMembers viewA inp.certA.newRoster inp.certA.revoked &&
  allActiveMembers viewB inp.certA.newRoster inp.certA.revoked &&
  allBoundToEpoch viewA inp.certA.toEpoch &&
  allBoundToEpoch viewB inp.certA.toEpoch &&
  allowEquivQuorumClock nowTick deltaMax maxSkew inp.certA.fNew expectedSeq inp.certA.toEpoch
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d


/-! ### T13.1 — Naive Reconfiguration Counterexamples -/

def exAnchor : Roster := [1, 2, 3, 4]

def exCleanCert : HandoffCert :=
  ⟨3, 4, [1, 2, 3, 4], 1, [1, 2, 3, 5], 1, [4], [1, 2, 3], [1, 2, 3], true, true⟩

def exEvidence : List RevocationEvidence :=
  [⟨4, ⟨4, 10, 3, 98, true⟩, ⟨4, 10, 3, 10, true⟩⟩]

def exCleanInput : ReconfigInput := ⟨3, exAnchor, 1, exCleanCert, exCleanCert, exEvidence⟩

def exCleanSamples : List SignedSample :=
  [⟨1, 11, 4, 95, true⟩, ⟨2, 11, 4, 96, true⟩, ⟨3, 11, 4, 97, true⟩, ⟨5, 11, 4, 96, true⟩]

/-- Forged e+1 roster proposed by compromised old-epoch signer 4 without old-quorum authorization. -/
def exForgedNoOldQuorum : HandoffCert :=
  ⟨3, 4, [1, 2, 3, 4], 1, [4, 6, 7, 8], 1, [], [4], [4, 6, 7], true, true⟩

/-- Revoked equivocator 4 re-admitted into the proposed e+1 roster. -/
def exRevokedReadmitted : HandoffCert :=
  ⟨3, 4, [1, 2, 3, 4], 1, [1, 2, 4, 5], 1, [4], [1, 2, 3], [1, 2, 4], true, true⟩

/-- Epoch rollback: handoff claims toEpoch = fromEpoch (replay of an old epoch). -/
def exEpochRollback : HandoffCert :=
  ⟨3, 3, [1, 2, 3, 4], 1, [1, 2, 3, 5], 1, [4], [1, 2, 3], [1, 2, 3], true, true⟩

/-- Conflicting e+1 roster [1, 2, 3, 6] endorsed by an overlapping old quorum [2, 3, 4]
    (signer 4 is not revoked in this split-brain attempt). -/
def exSplitBrainCert : HandoffCert :=
  ⟨3, 4, [1, 2, 3, 4], 1, [1, 2, 3, 6], 1, [], [2, 3, 4], [1, 2, 3], true, true⟩

def exSplitBrainOther : HandoffCert :=
  ⟨3, 4, [1, 2, 3, 4], 1, [1, 2, 3, 5], 1, [], [1, 2, 3], [1, 2, 3], true, true⟩

def exStaleSignerSamples : List SignedSample :=
  [⟨1, 11, 4, 95, true⟩, ⟨2, 11, 4, 96, true⟩, ⟨3, 11, 4, 97, true⟩, ⟨4, 11, 4, 96, true⟩]

def exStaleEpochSamples : List SignedSample :=
  [⟨1, 11, 3, 95, true⟩, ⟨2, 11, 3, 96, true⟩, ⟨3, 11, 3, 97, true⟩, ⟨5, 11, 3, 96, true⟩]

theorem T13_1_forged_handoff_without_old_quorum_naive_accepts :
    naiveHandoffAccepted exForgedNoOldQuorum = true ∧
    oldQuorumAuthorized exAnchor [] exForgedNoOldQuorum.oldQuorumSigs 1 = false ∧
    handoffValid 3 exAnchor 1 [] exForgedNoOldQuorum = false := by
  decide

theorem T13_1_revoked_equivocator_readmitted_naive_accepts :
    naiveHandoffAccepted exRevokedReadmitted = true ∧
    disjointFrom exRevokedReadmitted.revoked exRevokedReadmitted.newRoster = false ∧
    handoffValid 3 exAnchor 1 exEvidence exRevokedReadmitted = false := by
  decide

theorem T13_1_epoch_rollback_naive_accepts :
    naiveHandoffAccepted exEpochRollback = true ∧
    handoffValid 3 exAnchor 1 exEvidence exEpochRollback = false := by
  decide

theorem T13_1_stale_revoked_signer_sample_naive_accepts :
    allowNaiveReconfig exCleanInput exStaleSignerSamples 1 100 5 5 20 20 = true ∧
    allActiveMembers exStaleSignerSamples exCleanCert.newRoster exCleanCert.revoked = false := by
  decide

theorem T13_1_stale_epoch_sample_naive_accepts :
    allowNaiveReconfig exCleanInput exStaleEpochSamples 1 100 5 5 20 20 = true ∧
    allBoundToEpoch exStaleEpochSamples exCleanCert.toEpoch = false := by
  decide

theorem T13_1_split_brain_handoff_naive_accepts :
    naiveHandoffAccepted exSplitBrainCert = true ∧
    naiveHandoffAccepted exSplitBrainOther = true ∧
    certsConsistent exSplitBrainCert exSplitBrainOther = false ∧
    canonicalRoster exSplitBrainCert.newRoster ≠ canonicalRoster exSplitBrainOther.newRoster := by
  decide

/-! ### T13.1 — Joint Quorum-Handoff Soundness & Post-Rotation Forgery Impossibility -/

theorem allow_implies_handoff_valid
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certA = true ∧
    handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certB = true ∧
    certsConsistent inp.certA inp.certB = true ∧
    allActiveMembers viewA inp.certA.newRoster inp.certA.revoked = true ∧
    allActiveMembers viewB inp.certA.newRoster inp.certA.revoked = true ∧
    allBoundToEpoch viewA inp.certA.toEpoch = true ∧
    allBoundToEpoch viewB inp.certA.toEpoch = true ∧
    allowEquivQuorumClock nowTick deltaMax maxSkew inp.certA.fNew expectedSeq inp.certA.toEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  unfold allowReconfigQuorumClock at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem handoffValid_components {anchorEpoch : Nat} {anchor : Roster} {fOld : Nat}
    {ev : List RevocationEvidence} {c : HandoffCert}
    (h : handoffValid anchorEpoch anchor fOld ev c = true) :
    certWellFormed anchorEpoch anchor fOld c = true ∧
    c.oldSigsValid = true ∧
    c.newSigsValid = true ∧
    oldQuorumAuthorized anchor c.revoked c.oldQuorumSigs fOld = true ∧
    newQuorumEndorsed c.newRoster c.revoked c.newQuorumSigs c.fNew = true ∧
    disjointFrom c.revoked c.newRoster = true ∧
    evidenceJustified ev c.revoked = true := by
  unfold handoffValid at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- T13.1: an accepted e+1 handoff carries both old-quorum authorization and
    new-quorum endorsement with valid signature flags. -/
theorem T13_1_joint_handoff_soundness
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    oldQuorumAuthorized inp.anchorRoster inp.certA.revoked inp.certA.oldQuorumSigs inp.fOld = true ∧
    newQuorumEndorsed inp.certA.newRoster inp.certA.revoked inp.certA.newQuorumSigs inp.certA.fNew = true ∧
    inp.certA.oldSigsValid = true ∧ inp.certA.newSigsValid = true ∧
    2 * inp.certA.oldQuorumSigs.length > inp.anchorRoster.length ∧
    inp.certA.oldQuorumSigs.length ≥ 2 * inp.fOld + 1 ∧
    2 * inp.certA.newQuorumSigs.length > inp.certA.newRoster.length ∧
    inp.certA.newQuorumSigs.length ≥ 2 * inp.certA.fNew + 1 := by
  have hv := (allow_implies_handoff_valid inp nowTick deltaMax maxSkew expectedSeq viewA viewB echo
    localView wm hb minWmSeq minHbSeq clr d h).1
  have hc := handoffValid_components hv
  have ho := hc.2.2.2.1
  have hn := hc.2.2.2.2.1
  unfold oldQuorumAuthorized at ho
  unfold newQuorumEndorsed at hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, strictMajority] at ho hn
  exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.1, hc.2.2.1,
    ho.1.2, ho.2, hn.1.2, hn.2⟩

/-- T13.1: revoked equivocators are strictly excluded from the active e+1 roster. -/
theorem T13_1_revoked_excluded_from_new_roster
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    ∀ r ∈ inp.certA.revoked, r ∉ inp.certA.newRoster := by
  have hv := (allow_implies_handoff_valid inp nowTick deltaMax maxSkew expectedSeq viewA viewB echo
    localView wm hb minWmSeq minHbSeq clr d h).1
  exact not_mem_of_disjointFrom (handoffValid_components hv).2.2.2.2.2.1

/-- T13.1: every accepted revocation is backed by equivocation evidence. -/
theorem T13_1_revocation_requires_equivocation_evidence
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    evidenceJustified inp.evidence inp.certA.revoked = true := by
  have hv := (allow_implies_handoff_valid inp nowTick deltaMax maxSkew expectedSeq viewA viewB echo
    localView wm hb minWmSeq minHbSeq clr d h).1
  exact (handoffValid_components hv).2.2.2.2.2.2

theorem certWellFormed_anchor {anchorEpoch : Nat} {anchor : Roster} {fOld : Nat} {c : HandoffCert}
    (h : certWellFormed anchorEpoch anchor fOld c = true) :
    c.fromEpoch = anchorEpoch ∧ c.toEpoch = anchorEpoch + 1 ∧
    rosterEq c.anchorRoster anchor = true ∧ c.fOld = fOld ∧
    anchor.Nodup ∧ anchor.length ≥ 3 * fOld + 1 ∧
    c.newRoster.Nodup ∧ c.newRoster.length ≥ 3 * c.fNew + 1 := by
  unfold certWellFormed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, nodupRoster] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- T13.1: monotonic epoch anchoring — an accepted handoff advances exactly e -> e+1
    from the verifier's trusted anchor epoch and anchor roster. -/
theorem T13_1_monotonic_epoch_anchoring
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    inp.certA.fromEpoch = inp.anchorEpoch ∧
    inp.certA.toEpoch = inp.anchorEpoch + 1 ∧
    canonicalRoster inp.certA.anchorRoster = canonicalRoster inp.anchorRoster ∧
    inp.certA.fromEpoch < inp.certA.toEpoch := by
  have hv := (allow_implies_handoff_valid inp nowTick deltaMax maxSkew expectedSeq viewA viewB echo
    localView wm hb minWmSeq minHbSeq clr d h).1
  have hw := certWellFormed_anchor (handoffValid_components hv).1
  exact ⟨hw.1, hw.2.1, rosterEq_eq hw.2.2.1, by omega⟩

/-- T13.1: post-rotation forgery impossibility — every accepted sample of either
    verifier is signed by an active e+1 roster member, is not from a revoked
    equivocator, and is bound to epoch e+1. -/
theorem T13_1_post_rotation_forgery_impossibility
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    (∀ s ∈ viewA, s.signer ∈ inp.certA.newRoster ∧ s.signer ∉ inp.certA.revoked ∧
      s.epoch = inp.anchorEpoch + 1) ∧
    (∀ s ∈ viewB, s.signer ∈ inp.certA.newRoster ∧ s.signer ∉ inp.certA.revoked ∧
      s.epoch = inp.anchorEpoch + 1) := by
  have hall := allow_implies_handoff_valid inp nowTick deltaMax maxSkew expectedSeq viewA viewB echo
    localView wm hb minWmSeq minHbSeq clr d h
  have hep := (certWellFormed_anchor (handoffValid_components hall.1).1).2.1
  have key : ∀ v : List SignedSample,
      allActiveMembers v inp.certA.newRoster inp.certA.revoked = true →
      allBoundToEpoch v inp.certA.toEpoch = true →
      ∀ s ∈ v, s.signer ∈ inp.certA.newRoster ∧ s.signer ∉ inp.certA.revoked ∧
        s.epoch = inp.anchorEpoch + 1 := by
    intro v hact hbnd s hs
    have h1 := (List.all_eq_true.mp hact) s hs
    have h2 := (List.all_eq_true.mp hbnd) s hs
    unfold activeMember at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 h2
    refine ⟨List.contains_iff_mem.mp h1.1, ?_, by omega⟩
    intro hm
    have := h1.2
    simp [hm] at this
  exact ⟨key viewA hall.2.2.2.1 hall.2.2.2.2.2.1, key viewB hall.2.2.2.2.1 hall.2.2.2.2.2.2.1⟩

/-- T13.1: a handoff lacking old-quorum authorization fails closed. -/
theorem T13_1_missing_old_quorum_fail_closed
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : oldQuorumAuthorized inp.anchorRoster inp.certA.revoked inp.certA.oldQuorumSigs inp.fOld = false) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  cases hh : handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certA
  · simp [allowReconfigQuorumClock, hh]
  · have := (handoffValid_components hh).2.2.2.1
    rw [h] at this
    exact absurd this (by simp)

/-- T13.1: a handoff lacking new-quorum endorsement fails closed. -/
theorem T13_1_missing_new_endorsement_fail_closed
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : newQuorumEndorsed inp.certA.newRoster inp.certA.revoked inp.certA.newQuorumSigs inp.certA.fNew = false) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  cases hh : handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certA
  · simp [allowReconfigQuorumClock, hh]
  · have := (handoffValid_components hh).2.2.2.2.1
    rw [h] at this
    exact absurd this (by simp)

/-- T13.1: post-rotation samples from stale or revoked signers fail closed. -/
theorem T13_1_stale_or_revoked_signer_sample_fail_closed
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allActiveMembers viewA inp.certA.newRoster inp.certA.revoked = false ∨
         allActiveMembers viewB inp.certA.newRoster inp.certA.revoked = false) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowReconfigQuorumClock, h]

/-- T13.1: post-rotation samples bound to a stale epoch fail closed. -/
theorem T13_1_stale_epoch_sample_fail_closed
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allBoundToEpoch viewA inp.certA.toEpoch = false ∨
         allBoundToEpoch viewB inp.certA.toEpoch = false) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowReconfigQuorumClock, h]


/-! ### T13.2 — Cross-Verifier Epoch-Transition Roster & Median Agreement -/

theorem certsConsistent_symm (c1 c2 : HandoffCert) :
    certsConsistent c1 c2 = certsConsistent c2 c1 := by
  unfold certsConsistent
  by_cases h : handoffTuple c1 = handoffTuple c2
  · simp [h]
  · have h' : handoffTuple c2 ≠ handoffTuple c1 := fun heq => h heq.symm
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

/-- T13.2: consistent handoff certificates agree on the canonical e+1 roster,
    the revocation set, the new fault bound, and the target epoch. -/
theorem T13_2_consistent_certs_agree_on_roster {c1 c2 : HandoffCert}
    (h : certsConsistent c1 c2 = true) :
    canonicalRoster c1.newRoster = canonicalRoster c2.newRoster ∧
    canonicalRoster c1.revoked = canonicalRoster c2.revoked ∧
    c1.fNew = c2.fNew ∧ c1.toEpoch = c2.toEpoch := by
  unfold certsConsistent at h
  have heq : handoffTuple c1 = handoffTuple c2 := eq_of_beq h
  unfold handoffTuple at heq
  simp only [Prod.mk.injEq] at heq
  exact ⟨heq.2.2.2.2.1, heq.2.2.2.2.2.2, heq.2.2.2.2.2.1, heq.2.1⟩

/-- T13.2: the old-quorum authorizations of any two valid handoffs from the same
    epoch-e anchor intersect (strict-majority intersection). -/
theorem T13_2_old_quorum_intersection {anchorEpoch : Nat} {anchor : Roster} {fOld : Nat}
    {ev1 ev2 : List RevocationEvidence} {c1 c2 : HandoffCert}
    (h1 : handoffValid anchorEpoch anchor fOld ev1 c1 = true)
    (h2 : handoffValid anchorEpoch anchor fOld ev2 c2 = true) :
    ∃ s, s ∈ c1.oldQuorumSigs ∧ s ∈ c2.oldQuorumSigs := by
  have hc1 := handoffValid_components h1
  have hc2 := handoffValid_components h2
  have hw1 := certWellFormed_anchor hc1.1
  have ho1 := hc1.2.2.2.1
  have ho2 := hc2.2.2.2.1
  unfold oldQuorumAuthorized at ho1 ho2
  simp only [Bool.and_eq_true, nodupRoster, decide_eq_true_eq, strictMajority] at ho1 ho2
  exact majority_intersect ho1.1.1.1.1 ho2.1.1.1.1 hw1.2.2.2.2.1
    (mem_of_subsetOf ho1.1.1.1.2) (mem_of_subsetOf ho2.1.1.1.2) ho1.1.2 ho2.1.2

/-- T13.2: if no old-epoch signer authorizes two conflicting handoffs (handoff
    non-equivocation), any two valid handoffs from a common anchor are consistent. -/
theorem T13_2_handoff_non_equivocation_implies_consistency {anchorEpoch : Nat} {anchor : Roster}
    {fOld : Nat} {ev1 ev2 : List RevocationEvidence} {c1 c2 : HandoffCert}
    (h1 : handoffValid anchorEpoch anchor fOld ev1 c1 = true)
    (h2 : handoffValid anchorEpoch anchor fOld ev2 c2 = true)
    (hnoeq : ∀ s, s ∈ c1.oldQuorumSigs → s ∈ c2.oldQuorumSigs → handoffTuple c1 = handoffTuple c2) :
    certsConsistent c1 c2 = true := by
  obtain ⟨s, hs1, hs2⟩ := T13_2_old_quorum_intersection h1 h2
  have := hnoeq s hs1 hs2
  simp [certsConsistent, this]

/-- T13.2: two honest verifiers that accept valid handoff certificates under joint
    observation agree on the active e+1 roster, revocation set, and quorum median. -/
theorem T13_2_cross_verifier_roster_and_median_agreement
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    canonicalRoster inp.certA.newRoster = canonicalRoster inp.certB.newRoster ∧
    canonicalRoster inp.certA.revoked = canonicalRoster inp.certB.revoked ∧
    inp.certA.fNew = inp.certB.fNew ∧
    inp.certA.toEpoch = inp.certB.toEpoch ∧
    sampleMedian viewA = sampleMedian viewB := by
  have hall := allow_implies_handoff_valid inp nowTick deltaMax maxSkew expectedSeq viewA viewB echo
    localView wm hb minWmSeq minHbSeq clr d h
  have hc := T13_2_consistent_certs_agree_on_roster hall.2.2.1
  have hni := T12_2_b3_noninterference_and_agreement nowTick deltaMax maxSkew inp.certA.fNew expectedSeq
    inp.certA.toEpoch viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hall.2.2.2.2.2.2.2
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hni.1⟩

/-- T13.2: split-brain handoff attempts (inconsistent certificates) fail closed. -/
theorem T13_2_split_brain_handoff_fail_closed
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : certsConsistent inp.certA inp.certB = false) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowReconfigQuorumClock, h]

/-- T13.2: an invalid handoff certificate held by either verifier fails closed. -/
theorem T13_2_invalid_handoff_fail_closed
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certA = false ∨
         handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certB = false) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowReconfigQuorumClock, h]

/-- T13.2: swapping the two verifiers' handoff certificates preserves consistency. -/
theorem T13_2_cross_verifier_cert_symmetry (inp : ReconfigInput) :
    certsConsistent inp.certB inp.certA = certsConsistent inp.certA inp.certB :=
  certsConsistent_symm _ _

/-! ### T13.3 — Epoch-Reconfigured Lease Noninterference, Completeness & Locality -/

/-- T13.3: under joint observation across the epoch transition, acceptance implies
    that every sample came from an active e+1 signer in epoch e+1, both verifiers
    derive the same median, no equivocation is present, and every digest entry is
    admissible — so secret-dependent stale-epoch or revoked-signer samples cannot
    cause a digest leak. -/
theorem T13_3_epoch_reconfigured_lease_noninterference
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    (∀ s ∈ viewA ++ viewB, s.signer ∈ inp.certA.newRoster ∧ s.signer ∉ inp.certA.revoked ∧
      s.epoch = inp.anchorEpoch + 1) ∧
    sampleMedian viewA = sampleMedian viewB ∧
    hasEquivocation (viewA ++ viewB ++ echo) = false ∧
    skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax = true ∧
    (∀ e ∈ d, entryAllowed (effectiveEclipseView localView wm hb) clr e = true) := by
  have hall := allow_implies_handoff_valid inp nowTick deltaMax maxSkew expectedSeq viewA viewB echo
    localView wm hb minWmSeq minHbSeq clr d h
  have hpost := T13_1_post_rotation_forgery_impossibility inp nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d h
  have hni := T12_2_b3_noninterference_and_agreement nowTick deltaMax maxSkew inp.certA.fNew expectedSeq
    inp.certA.toEpoch viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hall.2.2.2.2.2.2.2
  refine ⟨?_, hni.1, hni.2.2.1, hni.2.2.2.2.2.2.2.2.2.2.1, hni.2.2.2.2.2.2.2.2.2.2.2.2⟩
  intro s hs
  rcases List.mem_append.mp hs with hA | hB
  · exact hpost.1 s hA
  · exact hpost.2 s hB

/-- T13.3: clean epoch-rotation completeness — valid joint handoffs, active-member
    e+1 samples satisfying the AC-12 conditions are accepted. -/
theorem T13_3_clean_rotation_completeness
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hA : handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certA = true)
    (hB : handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certB = true)
    (hcons : certsConsistent inp.certA inp.certB = true)
    (hactA : allActiveMembers viewA inp.certA.newRoster inp.certA.revoked = true)
    (hactB : allActiveMembers viewB inp.certA.newRoster inp.certA.revoked = true)
    (hepA : allBoundToEpoch viewA inp.certA.toEpoch = true)
    (hepB : allBoundToEpoch viewB inp.certA.toEpoch = true)
    (hclock : allowEquivQuorumClock nowTick deltaMax maxSkew inp.certA.fNew expectedSeq inp.certA.toEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  simp [allowReconfigQuorumClock, hA, hB, hcons, hactA, hactB, hepA, hepB, hclock]

theorem T13_3_clean_rotation_witness :
    handoffValid 3 exAnchor 1 exEvidence exCleanCert = true ∧
    evidenceJustified exEvidence [4] = true ∧
    allowReconfigQuorumClock exCleanInput 100 5 5 11
      exCleanSamples exCleanSamples.reverse [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = true := by
  decide

theorem T13_3_digest_merge_iff
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr (d1 ++ d2) =
    (allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d1 &&
     allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d2) := by
  unfold allowReconfigQuorumClock
  rw [T12_3_digest_merge_iff]
  generalize
    (handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certA &&
     handoffValid inp.anchorEpoch inp.anchorRoster inp.fOld inp.evidence inp.certB &&
     certsConsistent inp.certA inp.certB &&
     allActiveMembers viewA inp.certA.newRoster inp.certA.revoked &&
     allActiveMembers viewB inp.certA.newRoster inp.certA.revoked &&
     allBoundToEpoch viewA inp.certA.toEpoch &&
     allBoundToEpoch viewB inp.certA.toEpoch) = pre
  cases pre <;> simp

theorem T13_3_partition_locality
    (inp : ReconfigInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) (p : Principal) (k : Epoch)
    (hunrel : ∀ e ∈ d, e.principal ≠ p) :
    let localView' : EpochVec := fun q => if q = p then k else localView q
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView' wm hb minWmSeq minHbSeq clr d =
    allowReconfigQuorumClock inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d := by
  intro localView'
  unfold allowReconfigQuorumClock
  rw [T12_3_partition_locality nowTick deltaMax maxSkew inp.certA.fNew expectedSeq inp.certA.toEpoch
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d p k hunrel]

end AC.ReconfigurableQuorumClock
