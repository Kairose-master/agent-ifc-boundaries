/-
  AC.WeakSubjectivity — Weak-Subjectivity Checkpoint Horizons & Long-Range
  Posterior-Corruption Bounds for Stale Light-Client Anchors (H-44, AC-15).

  Extends AC.ChainedHandoffLightClient (H-40, AC-14) by closing the long-range
  posterior-corruption gap: retired epoch-e_c signers whose unbonding window
  has elapsed can collude to forge a structurally valid compressed handoff
  chain from a stale anchor e_c. AC-15 binds every light-client verification
  to a weak-subjectivity checkpoint horizon K_max <= K_unbond and cross-verifier
  anchor-freshness agreement.

  Theorems:
    T15.1 — Weak-Subjectivity Horizon Soundness & Long-Range Retired-Key
            Forgery / Posterior-Corruption Impossibility.
    T15.2 — Cross-Verifier Anchor-Freshness Agreement, Checkpoint-Advance
            Monotonicity & Posterior-Bound Preservation Within Horizon.
    T15.3 — End-to-End Noninterference, Horizon-Tightening Monotonicity,
            Intermittent-Client Boundary Liveness & Partition Locality.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.ChainedHandoffLightClient

namespace AC.WeakSubjectivity

open AC
open AC.FederatedEpoch
open AC.GossipEclipse
open AC.ClockSkewLease
open AC.ByzantineQuorumClock
open AC.EquivocationQuorumClock
open AC.ReconfigurableQuorumClock
open AC.ChainedHandoffLightClient

/-- A weak-subjectivity checkpoint anchor held by a light-client verifier. -/
structure CheckpointAnchor where
  epoch         : Nat
  rosterDigest  : RosterDigest
  rosterSize    : Nat
  f             : Nat
  revoked       : List SignerId
  sourceTrusted : Bool
  invalidated   : Bool
deriving DecidableEq, Repr

/-- Full input to the AC-15 weak-subjectivity light-client gate. -/
structure WeakSubjectivityInput where
  currentEpoch     : Nat
  maxCheckpointAge : Nat
  unbondingHorizon : Nat
  checkpointA      : CheckpointAnchor
  checkpointB      : CheckpointAnchor
  targetEpoch      : Nat
  targetRoster     : Roster
  targetF          : Nat
  chainA           : List HandoffLink
  chainB           : List HandoffLink
deriving DecidableEq, Repr

/-- Age of a checkpoint anchor relative to the current epoch. -/
def checkpointAge (currentEpoch checkpointEpoch : Nat) : Nat :=
  currentEpoch - checkpointEpoch

/-- Posterior-corruption adversary predicate: retired keys from checkpointEpoch
    become corruptible once the checkpoint age strictly exceeds unbondingHorizon. -/
def retiredKeyCorruptible (currentEpoch checkpointEpoch unbondingHorizon : Nat) : Prop :=
  checkpointAge currentEpoch checkpointEpoch > unbondingHorizon

/-- Weak-subjectivity configuration check: K_max > 0, K_unbond > 0, K_max <= K_unbond. -/
def unbondingBoundOk (maxCheckpointAge unbondingHorizon : Nat) : Bool :=
  decide (maxCheckpointAge > 0) &&
  decide (unbondingHorizon > 0) &&
  decide (maxCheckpointAge ≤ unbondingHorizon)

/-- Checkpoint provenance trust and non-invalidation check. -/
def checkpointTrustOk (cp : CheckpointAnchor) : Bool :=
  cp.sourceTrusted && !cp.invalidated

/-- Weak-subjectivity horizon check for a checkpoint and target epoch. -/
def checkpointHorizonOk
    (currentEpoch checkpointEpoch targetEpoch maxCheckpointAge : Nat) : Bool :=
  decide (maxCheckpointAge > 0) &&
  decide (checkpointEpoch ≤ currentEpoch) &&
  decide (checkpointAge currentEpoch checkpointEpoch ≤ maxCheckpointAge) &&
  decide (checkpointEpoch ≤ targetEpoch) &&
  decide (targetEpoch ≤ currentEpoch)

/-- Cross-verifier checkpoint anchor consistency tuple. -/
abbrev CheckpointTuple := Nat × RosterDigest × Nat × Nat × RosterDigest

def checkpointTuple (cp : CheckpointAnchor) : CheckpointTuple :=
  (cp.epoch, cp.rosterDigest, cp.rosterSize, cp.f, revokedDigest cp.revoked)

def checkpointsConsistent (a b : CheckpointAnchor) : Bool :=
  checkpointTuple a == checkpointTuple b

/-- Full weak-subjectivity validity predicate for a single verifier's checkpoint. -/
def checkpointValid
    (cp : CheckpointAnchor)
    (currentEpoch targetEpoch maxCheckpointAge unbondingHorizon : Nat) : Bool :=
  checkpointTrustOk cp &&
  unbondingBoundOk maxCheckpointAge unbondingHorizon &&
  checkpointHorizonOk currentEpoch cp.epoch targetEpoch maxCheckpointAge

/-- Project a WeakSubjectivityInput to its underlying AC-14 LightClientInput
    anchored at checkpointA. -/
def toLightClientInput (inp : WeakSubjectivityInput) : LightClientInput :=
  { anchorEpoch        := inp.checkpointA.epoch
    anchorRosterDigest := inp.checkpointA.rosterDigest
    anchorRosterSize   := inp.checkpointA.rosterSize
    anchorF            := inp.checkpointA.f
    anchorRevoked      := inp.checkpointA.revoked
    targetEpoch        := inp.targetEpoch
    targetRoster       := inp.targetRoster
    targetF            := inp.targetF
    chainA             := inp.chainA
    chainB             := inp.chainB }

/-- Canonical AC-15 Weak-Subjectivity Light-Client Reference Monitor. -/
def allowWeakSubjectivity
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) : Bool :=
  checkpointValid inp.checkpointA inp.currentEpoch inp.targetEpoch inp.maxCheckpointAge inp.unbondingHorizon &&
  checkpointValid inp.checkpointB inp.currentEpoch inp.targetEpoch inp.maxCheckpointAge inp.unbondingHorizon &&
  checkpointsConsistent inp.checkpointA inp.checkpointB &&
  allowChainedHandoffLightClient (toLightClientInput inp)
    nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d

/-! ### T15.1 — Weak-Subjectivity Horizon Soundness & Posterior-Corruption Impossibility -/

theorem T15_1_stale_checkpointA_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hStale : checkpointAge inp.currentEpoch inp.checkpointA.epoch > inp.maxCheckpointAge) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hNotLe : ¬ (checkpointAge inp.currentEpoch inp.checkpointA.epoch ≤ inp.maxCheckpointAge) := by omega
  simp [allowWeakSubjectivity, checkpointValid, checkpointHorizonOk, hNotLe]

theorem T15_1_stale_checkpointB_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hStale : checkpointAge inp.currentEpoch inp.checkpointB.epoch > inp.maxCheckpointAge) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hNotLe : ¬ (checkpointAge inp.currentEpoch inp.checkpointB.epoch ≤ inp.maxCheckpointAge) := by omega
  simp [allowWeakSubjectivity, checkpointValid, checkpointHorizonOk, hNotLe]

theorem T15_1_future_checkpointA_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hFuture : inp.checkpointA.epoch > inp.currentEpoch) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hNotLe : ¬ (inp.checkpointA.epoch ≤ inp.currentEpoch) := by omega
  simp [allowWeakSubjectivity, checkpointValid, checkpointHorizonOk, hNotLe]

theorem T15_1_target_before_checkpoint_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hBefore : inp.targetEpoch < inp.checkpointA.epoch) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hNotLe : ¬ (inp.checkpointA.epoch ≤ inp.targetEpoch) := by omega
  simp [allowWeakSubjectivity, checkpointValid, checkpointHorizonOk, hNotLe]

theorem T15_1_target_after_current_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hAfter : inp.targetEpoch > inp.currentEpoch) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hNotLe : ¬ (inp.targetEpoch ≤ inp.currentEpoch) := by omega
  simp [allowWeakSubjectivity, checkpointValid, checkpointHorizonOk, hNotLe]

theorem T15_1_zero_horizon_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hZero : inp.maxCheckpointAge = 0) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowWeakSubjectivity, checkpointValid, unbondingBoundOk, hZero]

theorem T15_1_horizon_exceeds_unbonding_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hExceed : inp.maxCheckpointAge > inp.unbondingHorizon) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hNotLe : ¬ (inp.maxCheckpointAge ≤ inp.unbondingHorizon) := by omega
  simp [allowWeakSubjectivity, checkpointValid, unbondingBoundOk, hNotLe]

theorem T15_1_untrusted_checkpointA_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hUntrusted : inp.checkpointA.sourceTrusted = false) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowWeakSubjectivity, checkpointValid, checkpointTrustOk, hUntrusted]

theorem T15_1_invalidated_checkpointA_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hInv : inp.checkpointA.invalidated = true) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowWeakSubjectivity, checkpointValid, checkpointTrustOk, hInv]

theorem T15_1_untrusted_or_invalidated_checkpointB_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hBad : inp.checkpointB.sourceTrusted = false ∨ inp.checkpointB.invalidated = true) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases hBad with h | h <;>
    simp [allowWeakSubjectivity, checkpointValid, checkpointTrustOk, h]

/-- Core posterior-corruption impossibility theorem: whenever AC-15 allows a
    handoff, neither verifier's checkpoint anchor can be in the retired-key
    corruptible regime (age > unbondingHorizon). -/
theorem T15_1_posterior_corruption_impossibility
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hAllow : allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    ¬ retiredKeyCorruptible inp.currentEpoch inp.checkpointA.epoch inp.unbondingHorizon ∧
    ¬ retiredKeyCorruptible inp.currentEpoch inp.checkpointB.epoch inp.unbondingHorizon := by
  simp only [allowWeakSubjectivity, Bool.and_eq_true] at hAllow
  rcases hAllow with ⟨⟨⟨hA, hB⟩, _⟩, _⟩
  simp only [checkpointValid, unbondingBoundOk, checkpointHorizonOk, Bool.and_eq_true,
    decide_eq_true_eq] at hA hB
  rcases hA with ⟨⟨_, ⟨⟨_, _⟩, hKLeU⟩⟩, ⟨⟨⟨⟨_, _⟩, hAgeA⟩, _⟩, _⟩⟩
  rcases hB with ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, ⟨⟨⟨⟨_, _⟩, hAgeB⟩, _⟩, _⟩⟩
  constructor <;> unfold retiredKeyCorruptible <;> omega

/-- Every accepted compressed handoff chain spans at most K_max <= K_unbond epochs. -/
theorem T15_1_chain_span_within_unbonding
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hAllow : allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    inp.targetEpoch - inp.checkpointA.epoch ≤ inp.maxCheckpointAge ∧
    inp.targetEpoch - inp.checkpointA.epoch ≤ inp.unbondingHorizon ∧
    inp.chainA.length ≤ inp.maxCheckpointAge ∧
    inp.chainA.length ≤ inp.unbondingHorizon := by
  simp only [allowWeakSubjectivity, Bool.and_eq_true] at hAllow
  rcases hAllow with ⟨⟨⟨hA, _⟩, _⟩, hLC⟩
  simp only [checkpointValid, unbondingBoundOk, checkpointHorizonOk, Bool.and_eq_true,
    decide_eq_true_eq] at hA
  rcases hA with ⟨⟨_, ⟨⟨_, _⟩, hKLeU⟩⟩, ⟨⟨⟨⟨_, hCpLeCur⟩, hAgeA⟩, hCpLeT⟩, hTLeCur⟩⟩
  simp only [allowChainedHandoffLightClient, toLightClientInput, Bool.and_eq_true] at hLC
  rcases hLC with ⟨⟨⟨⟨⟨⟨⟨hChainA, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  simp only [chainValid, Bool.and_eq_true, decide_eq_true_eq] at hChainA
  rcases hChainA with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hSteps⟩, hEpochEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hExact := T14_1_chain_epoch_exact inp.chainA
    (initChainState inp.checkpointA.epoch inp.checkpointA.rosterDigest
      inp.checkpointA.rosterSize inp.checkpointA.f inp.checkpointA.revoked) hSteps
  have hTargetEq : inp.targetEpoch = inp.checkpointA.epoch + inp.chainA.length := by
    rw [← hEpochEq, hExact]
    rfl
  unfold checkpointAge at hAgeA
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem T15_1_revoked_signer_resurrection_impossible
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (x : SignerId)
    (hAllow : allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true)
    (hRev : x ∈ inp.checkpointA.revoked ∨ ∃ l ∈ inp.chainA, x ∈ l.linkRevoked) :
    x ∉ inp.targetRoster := by
  simp only [allowWeakSubjectivity, Bool.and_eq_true] at hAllow
  rcases hAllow with ⟨_, hLC⟩
  simp only [allowChainedHandoffLightClient, toLightClientInput, Bool.and_eq_true] at hLC
  rcases hLC with ⟨⟨⟨⟨⟨⟨⟨hChainA, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact T14_1_revoked_signer_resurrection_impossible
    inp.checkpointA.epoch inp.checkpointA.rosterDigest inp.checkpointA.rosterSize
    inp.checkpointA.f inp.checkpointA.revoked inp.targetEpoch inp.targetRoster inp.targetF
    inp.chainA hChainA x hRev

/-! ### T15.2 — Cross-Verifier Anchor-Freshness Agreement & Posterior-Bound Preservation -/

theorem T15_2_checkpointsConsistent_refl (cp : CheckpointAnchor) :
    checkpointsConsistent cp cp = true := by
  simp [checkpointsConsistent]

theorem T15_2_checkpointsConsistent_symm (a b : CheckpointAnchor)
    (h : checkpointsConsistent a b = true) :
    checkpointsConsistent b a = true := by
  simp only [checkpointsConsistent, beq_iff_eq] at h ⊢
  exact h.symm

theorem T15_2_checkpointsConsistent_trans (a b c : CheckpointAnchor)
    (h1 : checkpointsConsistent a b = true)
    (h2 : checkpointsConsistent b c = true) :
    checkpointsConsistent a c = true := by
  simp only [checkpointsConsistent, beq_iff_eq] at h1 h2 ⊢
  exact h1.trans h2

theorem T15_2_checkpoint_divergence_rejected
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hDiv : checkpointsConsistent inp.checkpointA inp.checkpointB = false) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowWeakSubjectivity, hDiv]

theorem T15_2_cross_verifier_anchor_and_target_agreement
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hAllow : allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    inp.checkpointA.epoch = inp.checkpointB.epoch ∧
    inp.checkpointA.rosterDigest = inp.checkpointB.rosterDigest ∧
    inp.checkpointA.rosterSize = inp.checkpointB.rosterSize ∧
    inp.checkpointA.f = inp.checkpointB.f ∧
    revokedDigest inp.checkpointA.revoked = revokedDigest inp.checkpointB.revoked ∧
    chainsConsistent inp.chainA inp.chainB = true ∧
    sampleMedian viewA = sampleMedian viewB := by
  simp only [allowWeakSubjectivity, Bool.and_eq_true] at hAllow
  rcases hAllow with ⟨⟨_, hCons⟩, hLC⟩
  simp only [checkpointsConsistent, checkpointTuple, beq_iff_eq, Prod.mk.injEq] at hCons
  rcases hCons with ⟨hEp, hDig, hSz, hF, hRev⟩
  have hT14 := T14_2_cross_verifier_target_roster_and_median_agreement
    (toLightClientInput inp) nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hLC
  simp only [allowChainedHandoffLightClient, toLightClientInput, Bool.and_eq_true] at hLC
  rcases hLC with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hChCons⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hEp, hDig, hSz, hF, hRev, hChCons, hT14.2.2.2⟩

theorem T15_2_checkpoint_advance_reduces_age
    (currentEpoch e1 e2 : Nat)
    (hLe : e1 ≤ e2) :
    checkpointAge currentEpoch e2 ≤ checkpointAge currentEpoch e1 := by
  unfold checkpointAge
  omega

theorem T15_2_checkpoint_advance_preserves_horizon
    (currentEpoch e1 e2 targetEpoch maxAge : Nat)
    (hOk : checkpointHorizonOk currentEpoch e1 targetEpoch maxAge = true)
    (h12 : e1 ≤ e2)
    (h2t : e2 ≤ targetEpoch) :
    checkpointHorizonOk currentEpoch e2 targetEpoch maxAge = true := by
  unfold checkpointHorizonOk checkpointAge at hOk ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk ⊢
  rcases hOk with ⟨⟨⟨⟨hPos, h1Cur⟩, hAge1⟩, h1T⟩, hTCur⟩
  exact ⟨⟨⟨⟨hPos, by omega⟩, by omega⟩, h2t⟩, hTCur⟩

theorem T15_2_posterior_bound_preserved_within_horizon
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hAllow : allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    ¬ retiredKeyCorruptible inp.currentEpoch inp.checkpointA.epoch inp.unbondingHorizon ∧
    allowChainedHandoffLightClient (toLightClientInput inp)
      nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true ∧
    allowEquivQuorumClock nowTick deltaMax maxSkew inp.targetF expectedSeq inp.targetEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  have hNoCorr := (T15_1_posterior_corruption_impossibility inp nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hAllow).1
  simp only [allowWeakSubjectivity, Bool.and_eq_true] at hAllow
  rcases hAllow with ⟨_, hLC⟩
  have hEq : allowEquivQuorumClock nowTick deltaMax maxSkew inp.targetF expectedSeq inp.targetEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
    simp only [allowChainedHandoffLightClient, toLightClientInput, Bool.and_eq_true] at hLC
    exact hLC.2
  exact ⟨hNoCorr, hLC, hEq⟩

/-! ### T15.3 — End-to-End Noninterference, Monotonicity, Liveness & Partition Locality -/

theorem T15_3_weak_subjectivity_noninterference
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hAllow : allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    ¬ retiredKeyCorruptible inp.currentEpoch inp.checkpointA.epoch inp.unbondingHorizon ∧
    (∀ e ∈ d, entryAllowed (effectiveEclipseView localView wm hb) clr e = true) ∧
    (∀ x, (x ∈ inp.checkpointA.revoked ∨ ∃ l ∈ inp.chainA, x ∈ l.linkRevoked) → x ∉ inp.targetRoster) ∧
    sampleMedian viewA = sampleMedian viewB ∧
    hasEquivocation (viewA ++ viewB ++ echo) = false ∧
    skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax = true := by
  have hPB := T15_2_posterior_bound_preserved_within_horizon inp nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hAllow
  have hNI := T14_3_light_client_noninterference (toLightClientInput inp)
    nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hPB.2.1
  exact ⟨hPB.1, hNI.1, hNI.2.1, hNI.2.2.2.1, hNI.2.2.2.2.1, hNI.2.2.2.2.2⟩

theorem T15_3_fail_closed_on_corrupted_chain
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hBad : chainValid inp.checkpointA.epoch inp.checkpointA.rosterDigest inp.checkpointA.rosterSize
      inp.checkpointA.f inp.checkpointA.revoked inp.targetEpoch inp.targetRoster inp.targetF
      inp.chainA = false) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hLC := T14_3_fail_closed_on_corrupted_chain (toLightClientInput inp)
    nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hBad
  simp [allowWeakSubjectivity, hLC]

theorem T15_3_fail_closed_on_stale_target_sample
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (s : SignedSample) (hMem : s ∈ viewA) (hStale : s.epoch ≠ inp.targetEpoch) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hLC := T14_3_fail_closed_on_stale_target_sample (toLightClientInput inp)
    nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d s hMem hStale
  simp [allowWeakSubjectivity, hLC]

/-- Horizon-tightening monotonicity: relaxing K_max (within K_unbond) can only
    preserve allowed requests; equivalently, tightening K_max is fail-closed. -/
theorem T15_3_horizon_tightening_monotone
    (inp : WeakSubjectivityInput) (kTight kWide : Nat)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hLe : kTight ≤ kWide)
    (hWideOk : kWide ≤ inp.unbondingHorizon)
    (hAllowTight : allowWeakSubjectivity { inp with maxCheckpointAge := kTight }
      nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    allowWeakSubjectivity { inp with maxCheckpointAge := kWide }
      nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  simp only [allowWeakSubjectivity, checkpointValid, unbondingBoundOk, checkpointHorizonOk,
    toLightClientInput, Bool.and_eq_true, decide_eq_true_eq] at hAllowTight ⊢
  rcases hAllowTight with ⟨⟨⟨⟨⟨hTA, ⟨⟨hK1Pos, hUPos⟩, _⟩⟩, ⟨⟨⟨⟨_, hCpALe⟩, hAgeA⟩, hCpAT⟩, hTCur⟩⟩,
    ⟨⟨hTB, _⟩, ⟨⟨⟨⟨_, hCpBLe⟩, hAgeB⟩, hCpBT⟩, _⟩⟩⟩, hCons⟩, hLC⟩
  refine ⟨⟨⟨⟨⟨hTA, ⟨⟨by omega, hUPos⟩, hWideOk⟩⟩, ⟨⟨⟨⟨by omega, hCpALe⟩, by omega⟩, hCpAT⟩, hTCur⟩⟩,
    ⟨⟨hTB, ⟨⟨by omega, hUPos⟩, hWideOk⟩⟩, ⟨⟨⟨⟨by omega, hCpBLe⟩, by omega⟩, hCpBT⟩, hTCur⟩⟩⟩, hCons⟩, hLC⟩

theorem T15_3_clean_intermittent_liveness_completeness
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hTrustA : checkpointTrustOk inp.checkpointA = true)
    (hTrustB : checkpointTrustOk inp.checkpointB = true)
    (hUnbond : unbondingBoundOk inp.maxCheckpointAge inp.unbondingHorizon = true)
    (hHorA : checkpointHorizonOk inp.currentEpoch inp.checkpointA.epoch inp.targetEpoch inp.maxCheckpointAge = true)
    (hHorB : checkpointHorizonOk inp.currentEpoch inp.checkpointB.epoch inp.targetEpoch inp.maxCheckpointAge = true)
    (hCons : checkpointsConsistent inp.checkpointA inp.checkpointB = true)
    (hLC : allowChainedHandoffLightClient (toLightClientInput inp)
      nowTick deltaMax maxSkew expectedSeq viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  simp [allowWeakSubjectivity, checkpointValid, hTrustA, hTrustB, hUnbond, hHorA, hHorB, hCons, hLC]

theorem T15_3_digest_merge_iff
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr (d1 ++ d2) =
    (allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d1 &&
     allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d2) := by
  unfold allowWeakSubjectivity
  rw [T14_3_digest_merge_iff]
  generalize
    (checkpointValid inp.checkpointA inp.currentEpoch inp.targetEpoch inp.maxCheckpointAge inp.unbondingHorizon &&
     checkpointValid inp.checkpointB inp.currentEpoch inp.targetEpoch inp.maxCheckpointAge inp.unbondingHorizon &&
     checkpointsConsistent inp.checkpointA inp.checkpointB) = pre
  cases pre <;> simp

theorem T15_3_partition_locality
    (inp : WeakSubjectivityInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat)
    (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) (p : Principal) (k : Epoch)
    (hunrel : ∀ e ∈ d, e.principal ≠ p) :
    let localView' : EpochVec := fun q => if q = p then k else localView q
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView' wm hb minWmSeq minHbSeq clr d =
    allowWeakSubjectivity inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d := by
  intro localView'
  unfold allowWeakSubjectivity
  rw [T14_3_partition_locality (toLightClientInput inp) nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d p k hunrel]

/-! ### Constructive Witnesses (Long-Range Forgery Separation & Boundary Liveness) -/

private def wsLink (eFrom eTo : Nat) (rFrom rTo : Roster) (revFrom revAdded : List SignerId) : HandoffLink :=
  { fromEpoch := eFrom
    toEpoch := eTo
    fromRosterDigest := rosterDigest rFrom
    toRosterDigest := rosterDigest rTo
    fromRosterSize := rFrom.length
    toRosterSize := rTo.length
    fOld := 1
    fNew := 1
    oldEndorserCount := 3
    newEndorserCount := 3
    oldAggSigValid := true
    newAggSigValid := true
    linkRevoked := revAdded
    linkRevocationJustified := true
    fromRevokedDigest := revokedDigest revFrom
    toRevokedDigest := revokedDigest (mergeRevoked revFrom revAdded)
    revokedSignerIncluded := false
    equivocatingLink := false }

private def wsCleanChain : List HandoffLink :=
  [ wsLink 3 4 [1, 2, 3, 4] [1, 2, 3, 5] [] [4],
    wsLink 4 5 [1, 2, 3, 5] [1, 2, 5, 6] [4] [3],
    wsLink 5 6 [1, 2, 5, 6] [1, 5, 6, 7] [3, 4] [] ]

private def wsTargetSamples : List SignedSample :=
  [ ⟨1, 20, 6, 95, true⟩, ⟨5, 20, 6, 96, true⟩,
    ⟨6, 20, 6, 97, true⟩, ⟨7, 20, 6, 96, true⟩ ]

private def wsAnchorClean : CheckpointAnchor :=
  { epoch := 3
    rosterDigest := rosterDigest [1, 2, 3, 4]
    rosterSize := 4
    f := 1
    revoked := []
    sourceTrusted := true
    invalidated := false }

/-- Stale checkpoint (e_c = 3, e_cur = 15, K_max = 6, K_unbond = 8):
    retired e_c=3 keys are beyond unbonding (15 - 3 = 12 > 8).
    AC-14 accepts the structurally valid chain; AC-15 rejects it! -/
private def wsStaleLongRangeInput : WeakSubjectivityInput :=
  { currentEpoch := 15
    maxCheckpointAge := 6
    unbondingHorizon := 8
    checkpointA := wsAnchorClean
    checkpointB := wsAnchorClean
    targetEpoch := 6
    targetRoster := [1, 5, 6, 7]
    targetF := 1
    chainA := wsCleanChain
    chainB := wsCleanChain }

/-- Exact horizon boundary (e_c = 3, e_cur = 9, K_max = 6, K_unbond = 6):
    intermittently connected light client reconnecting at age = K_max = 6. -/
private def wsBoundaryCleanInput : WeakSubjectivityInput :=
  { currentEpoch := 9
    maxCheckpointAge := 6
    unbondingHorizon := 6
    checkpointA := wsAnchorClean
    checkpointB := wsAnchorClean
    targetEpoch := 6
    targetRoster := [1, 5, 6, 7]
    targetF := 1
    chainA := wsCleanChain
    chainB := wsCleanChain }

theorem T15_1_ac14_vs_ac15_long_range_forgery_witness :
    retiredKeyCorruptible wsStaleLongRangeInput.currentEpoch wsStaleLongRangeInput.checkpointA.epoch
      wsStaleLongRangeInput.unbondingHorizon ∧
    allowChainedHandoffLightClient (toLightClientInput wsStaleLongRangeInput) 100 5 5 20
      wsTargetSamples wsTargetSamples [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = true ∧
    allowWeakSubjectivity wsStaleLongRangeInput 100 5 5 20
      wsTargetSamples wsTargetSamples [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = false := by
  refine ⟨by unfold retiredKeyCorruptible checkpointAge wsStaleLongRangeInput wsAnchorClean; decide,
    by decide, by decide⟩

theorem T15_3_clean_boundary_liveness_witness :
    checkpointAge wsBoundaryCleanInput.currentEpoch wsBoundaryCleanInput.checkpointA.epoch =
      wsBoundaryCleanInput.maxCheckpointAge ∧
    allowWeakSubjectivity wsBoundaryCleanInput 100 5 5 20
      wsTargetSamples wsTargetSamples.reverse [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = true := by
  decide

end AC.WeakSubjectivity
