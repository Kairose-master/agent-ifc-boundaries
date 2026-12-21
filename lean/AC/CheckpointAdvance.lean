/-
  AC.CheckpointAdvance — Verified Checkpoint-Advance & Sub-Chain Compaction under
  Sustained Churn-Budget Exhaustion (H-49, AC-17).

  Extends AC.AdaptiveHorizon (H-46, AC-16) with a minimal quorum-certified
  checkpoint-advance and sub-chain compaction rule that safely resets cumulative
  signer churn and re-anchors D(chain) strictly to the post-checkpoint suffix
  without reopening retired-key posterior corruption across compacted prefixes.

  Theorems:
    T17.1 — Prefix-Verified Checkpoint Advance & Retired-Key Seal Soundness.
    T17.2 — Churn-Budget Renewal & Effective-Horizon Re-Anchoring Completeness.
    T17.3 — Cross-Verifier Compaction Consistency & Tamper-Evident Advance Certificate Agreement.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.AdaptiveHorizon

namespace AC.CheckpointAdvance

open AC
open AC.FederatedEpoch
open AC.GossipEclipse
open AC.ClockSkewLease
open AC.ByzantineQuorumClock
open AC.EquivocationQuorumClock
open AC.ReconfigurableQuorumClock
open AC.ChainedHandoffLightClient
open AC.WeakSubjectivity
open AC.AdaptiveHorizon

/-- Quorum-certified checkpoint-advance and sub-chain compaction certificate. -/
structure CheckpointAdvanceCert where
  oldCheckpointEpoch  : Nat
  newCheckpointEpoch  : Nat
  certifiedAtEpoch    : Nat
  quorumSignatures    : Nat
  quorumThreshold     : Nat
  rosterSize          : Nat
  prefixVerified      : Bool
  sealedPrefixChurn   : Nat
  prefixDigestHash    : Nat
  compactedAnchorHash : Nat
deriving DecidableEq, Repr

/-- Deterministic fail-closed verdict / rejection reason codes matching Rust & Node enforcement. -/
inductive CompactionRejectCode where
  | ok
  | emptyCompactedPrefix
  | advanceQuorumUncertified
  | unverifiedPrefixCompaction
  | prefixUnbondingFloorViolated
  | prefixLinkChurnLimitExceeded
  | prefixChurnBudgetExceeded
  | tamperedCompactionCert
  | checkpointEpochRollbackOrMismatch
  | staleOrFutureAdvanceCert
  | prefixSealPosteriorCorruption
  | crossVerifierCompactionDivergence
  | suffixAdaptiveRejected
deriving DecidableEq, Repr

/-- BFT 2/3+ supermajority quorum certification predicate for a checkpoint advance. -/
def quorumCertified (cert : CheckpointAdvanceCert) : Bool :=
  decide (cert.quorumThreshold > 0) &&
  decide (cert.quorumThreshold ≤ cert.rosterSize) &&
  decide (3 * cert.quorumThreshold > 2 * cert.rosterSize) &&
  decide (cert.quorumSignatures ≥ cert.quorumThreshold)

/-- Retired-key seal check on a single compacted prefix link:
    the advance certificate must have been sealed at or before the link's unbonding deadline. -/
def prefixLinkSealedOk
    (pol : AdaptiveHorizonPolicy) (certifiedAtEpoch : Nat)
    (l : AdaptiveHandoffLink) : Bool :=
  decide (pol.minUnbond > 0) &&
  decide (l.unbondingHorizon ≥ pol.minUnbond) &&
  decide (l.linkChurn ≤ pol.maxLinkChurn) &&
  decide (certifiedAtEpoch ≤ linkDeadline l)

/-- Prefix-level adaptive & retired-key seal check prior to compaction. -/
def prefixCompactionOk
    (pol : AdaptiveHorizonPolicy) (priorAnchor currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref : List AdaptiveHandoffLink) : Bool :=
  !(pref.isEmpty) &&
  quorumCertified cert &&
  cert.prefixVerified &&
  decide (pol.minUnbond > 0) &&
  pref.all (fun l => decide (l.unbondingHorizon ≥ pol.minUnbond)) &&
  pref.all (fun l => decide (l.linkChurn ≤ pol.maxLinkChurn)) &&
  decide (totalChurn pref ≤ pol.maxTotalChurn) &&
  decide (cert.sealedPrefixChurn = totalChurn pref) &&
  decide (cert.oldCheckpointEpoch = priorAnchor) &&
  decide (cert.newCheckpointEpoch > cert.oldCheckpointEpoch) &&
  decide (cert.certifiedAtEpoch ≥ cert.newCheckpointEpoch) &&
  decide (cert.certifiedAtEpoch ≤ currentEpoch) &&
  pref.all (fun l => decide (cert.certifiedAtEpoch ≤ linkDeadline l))

/-- Compacted cumulative churn after sealing pref: depends strictly on suffix. -/
def compactedTotalChurn (_pref suffix : List AdaptiveHandoffLink) : Nat :=
  totalChurn suffix

/-- Compacted effective deadline after sealing pref: re-anchored strictly to suffix. -/
def compactedEffectiveDeadline (newBase : Nat) (_pref suffix : List AdaptiveHandoffLink) : Nat :=
  effectiveDeadline newBase suffix

/-- Single-verifier fail-closed checkpoint-advance & compaction gate. -/
def checkpointAdvanceOk
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink)
    (wsAllowed : Bool) : Bool :=
  prefixCompactionOk pol priorAnchor currentEpoch cert pref &&
  chainAdaptiveOk pol targetEpoch currentEpoch suffix &&
  wsAllowed

/-- Deterministic single-verifier rejection code matching Rust & Node enforcement order. -/
def checkpointAdvanceCode
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink)
    (wsAllowed : Bool) : CompactionRejectCode :=
  if pref.isEmpty then
    .emptyCompactedPrefix
  else if !quorumCertified cert then
    .advanceQuorumUncertified
  else if !cert.prefixVerified then
    .unverifiedPrefixCompaction
  else if !(decide (pol.minUnbond > 0)) || pref.any (fun l => decide (l.unbondingHorizon < pol.minUnbond)) then
    .prefixUnbondingFloorViolated
  else if pref.any (fun l => decide (l.linkChurn > pol.maxLinkChurn)) then
    .prefixLinkChurnLimitExceeded
  else if decide (totalChurn pref > pol.maxTotalChurn) then
    .prefixChurnBudgetExceeded
  else if decide (cert.sealedPrefixChurn ≠ totalChurn pref) then
    .tamperedCompactionCert
  else if decide (cert.oldCheckpointEpoch ≠ priorAnchor) || decide (cert.newCheckpointEpoch ≤ cert.oldCheckpointEpoch) then
    .checkpointEpochRollbackOrMismatch
  else if decide (cert.certifiedAtEpoch < cert.newCheckpointEpoch) || decide (cert.certifiedAtEpoch > currentEpoch) then
    .staleOrFutureAdvanceCert
  else if pref.any (fun l => decide (cert.certifiedAtEpoch > linkDeadline l)) then
    .prefixSealPosteriorCorruption
  else if !(chainAdaptiveOk pol targetEpoch currentEpoch suffix) || !wsAllowed then
    .suffixAdaptiveRejected
  else
    .ok

/-- Cross-verifier compaction consistency predicate (T17.3). -/
def crossVerifierCompactionConsistent
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) : Bool :=
  decide (certA = certB) &&
  decide (prefA = prefB) &&
  decide (suffixA = suffixB)

/-- Joint two-verifier checkpoint-advance & compaction gate. -/
def allowJointCheckpointAdvance
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink)
    (wsAllowed : Bool) : Bool :=
  checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch certA prefA suffixA wsAllowed &&
  checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch certB prefB suffixB wsAllowed &&
  crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB

/-- Joint deterministic rejection code evaluator. -/
def jointCheckpointAdvanceCode
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink)
    (wsAllowed : Bool) : CompactionRejectCode :=
  if !crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB then
    .crossVerifierCompactionDivergence
  else
    checkpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA prefA suffixA wsAllowed

/-- Helper constructor for concrete witness HandoffLinks. -/
def mkWitnessHandoffLink (fromE toE : Nat) : HandoffLink :=
  { fromEpoch := fromE
    toEpoch := toE
    fromRosterDigest := [1, 2, 3, 4]
    toRosterDigest := [1, 2, 3, 5]
    fromRosterSize := 4
    toRosterSize := 4
    fOld := 1
    fNew := 1
    oldEndorserCount := 3
    newEndorserCount := 3
    oldAggSigValid := true
    newAggSigValid := true
    linkRevoked := []
    linkRevocationJustified := true
    fromRevokedDigest := []
    toRevokedDigest := []
    revokedSignerIncluded := false
    equivocatingLink := false }

/-! ### Helper lemmas on list churn and deadlines -/

theorem totalChurn_append (p s : List AdaptiveHandoffLink) :
    totalChurn (p ++ s) = totalChurn p + totalChurn s := by
  induction p with
  | nil => simp [totalChurn]
  | cons l ls ih =>
    simp [totalChurn, ih, Nat.add_assoc]

theorem effectiveDeadline_le_base (base : Nat) (s : List AdaptiveHandoffLink) :
    effectiveDeadline base s ≤ base := by
  induction s with
  | nil => exact Nat.le_refl base
  | cons x xs ihs =>
    simp only [effectiveDeadline]
    exact Nat.le_trans (Nat.min_le_right _ _) ihs

theorem effectiveDeadline_append (base : Nat) (p s : List AdaptiveHandoffLink) :
    effectiveDeadline base (p ++ s) =
      Nat.min (effectiveDeadline base p) (effectiveDeadline base s) := by
  induction p with
  | nil =>
    simp only [List.nil_append, effectiveDeadline]
    exact (Nat.min_eq_right (effectiveDeadline_le_base base s)).symm
  | cons l ls ih =>
    simp only [List.cons_append, effectiveDeadline, ih, Nat.min_assoc]

theorem effectiveDeadline_suffix_ge_full (base : Nat) (p s : List AdaptiveHandoffLink) :
    effectiveDeadline base (p ++ s) ≤ effectiveDeadline base s := by
  rw [effectiveDeadline_append]
  exact Nat.min_le_right _ _

theorem list_all_mem_iff {α : Type} (f : α → Bool) (xs : List α) :
    xs.all f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp [List.all, Bool.and_eq_true, ih]

theorem list_any_true_iff {α : Type} (f : α → Bool) (xs : List α) :
    xs.any f = true ↔ ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp [List.any, Bool.or_eq_true, ih]

/-! ### T17.1 — Prefix-Verified Checkpoint Advance & Retired-Key Seal Soundness -/

theorem T17_1_prefix_seal_prevents_posterior_corruption
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink)
    (wsAllowed : Bool)
    (hok : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = true) :
    (∀ l ∈ pref, perLinkSlashable cert.certifiedAtEpoch l ∧
                 l.unbondingHorizon ≥ pol.minUnbond ∧
                 l.linkChurn ≤ pol.maxLinkChurn) ∧
    totalChurn pref ≤ pol.maxTotalChurn ∧
    cert.sealedPrefixChurn = totalChurn pref ∧
    cert.oldCheckpointEpoch = priorAnchor ∧
    cert.newCheckpointEpoch > cert.oldCheckpointEpoch ∧
    cert.certifiedAtEpoch ≥ cert.newCheckpointEpoch ∧
    cert.certifiedAtEpoch ≤ currentEpoch ∧
    cert.prefixVerified = true := by
  simp only [checkpointAdvanceOk, prefixCompactionOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hPv⟩, _⟩, hFl⟩, hLc⟩, hTc⟩, hSc⟩, hOld⟩, hNew⟩, hCertLo⟩, hCertHi⟩, hSeal⟩, _⟩, _⟩
  rw [list_all_mem_iff] at hFl hLc hSeal
  refine ⟨?_, hTc, hSc, hOld, hNew, hCertLo, hCertHi, hPv⟩
  intro l hl
  have h1 := hFl l hl
  have h2 := hLc l hl
  have h3 := hSeal l hl
  simp only [decide_eq_true_eq] at h1 h2 h3
  unfold linkDeadline at h3
  refine ⟨?_, h1, h2⟩
  unfold perLinkSlashable
  omega

theorem T17_1_reject_empty_prefix
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (suffix : List AdaptiveHandoffLink) (wsAllowed : Bool) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert [] suffix wsAllowed = false ∧
    checkpointAdvanceCode pol priorAnchor targetEpoch currentEpoch cert [] suffix wsAllowed = .emptyCompactedPrefix := by
  simp [checkpointAdvanceOk, prefixCompactionOk, checkpointAdvanceCode]

theorem T17_1_reject_uncertified_quorum
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hne : pref ≠ [])
    (hbad : quorumCertified cert = false) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false ∧
    checkpointAdvanceCode pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = .advanceQuorumUncertified := by
  cases pref with
  | nil => contradiction
  | cons l ls =>
    simp [checkpointAdvanceOk, prefixCompactionOk, checkpointAdvanceCode, hbad]

theorem T17_1_reject_unverified_prefix
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hne : pref ≠ []) (hq : quorumCertified cert = true)
    (hbad : cert.prefixVerified = false) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false ∧
    checkpointAdvanceCode pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = .unverifiedPrefixCompaction := by
  cases pref with
  | nil => contradiction
  | cons l ls =>
    simp [checkpointAdvanceOk, prefixCompactionOk, checkpointAdvanceCode, hq, hbad]

theorem T17_1_reject_epoch_rollback
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hroll : cert.newCheckpointEpoch ≤ cert.oldCheckpointEpoch) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    have hgt := hsound.2.2.2.2.1
    omega

theorem T17_1_reject_prior_anchor_mismatch
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hmis : cert.oldCheckpointEpoch ≠ priorAnchor) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    exact hmis hsound.2.2.2.1

theorem T17_1_reject_posterior_corruptible_prefix_link
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (l : AdaptiveHandoffLink) (hl : l ∈ pref)
    (hcorr : linkPosteriorCorruptible cert.certifiedAtEpoch l) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    have hslash := (hsound.1 l hl).1
    unfold perLinkSlashable at hslash
    unfold linkPosteriorCorruptible at hcorr
    omega

theorem T17_1_reject_tampered_churn_seal
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (htamp : cert.sealedPrefixChurn ≠ totalChurn pref) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    exact htamp hsound.2.2.1

theorem T17_1_reject_stale_advance_cert
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hstale : cert.certifiedAtEpoch < cert.newCheckpointEpoch) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    have hge := hsound.2.2.2.2.2.1
    omega

theorem T17_1_reject_future_advance_cert
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hfut : cert.certifiedAtEpoch > currentEpoch) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    have hle := hsound.2.2.2.2.2.2.1
    omega

theorem T17_1_reject_prefix_floor_violation
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (l : AdaptiveHandoffLink) (hl : l ∈ pref)
    (hfloor : l.unbondingHorizon < pol.minUnbond) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    have hf := (hsound.1 l hl).2.1
    omega

theorem T17_1_reject_prefix_link_churn_violation
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (l : AdaptiveHandoffLink) (hl : l ∈ pref)
    (hch : l.linkChurn > pol.maxLinkChurn) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    have hc := (hsound.1 l hl).2.2
    omega

theorem T17_1_reject_prefix_total_churn_violation
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hch : totalChurn pref > pol.maxTotalChurn) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = false := by
  cases h : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed
  · rfl
  · exfalso
    have hsound := T17_1_prefix_seal_prevents_posterior_corruption
      pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed h
    have ht := hsound.2.1
    omega

/-- Concrete witness for T17.1: sealing a prefix AFTER a prefix link's signing roster unbonded
    reopens retired-key posterior corruption; AC-17 strictly rejects with .prefixSealPosteriorCorruption. -/
theorem T17_1_posterior_corruption_counterexample :
    ∃ (pol : AdaptiveHorizonPolicy) (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink),
      (∃ l ∈ pref, linkPosteriorCorruptible cert.certifiedAtEpoch l) ∧
      checkpointAdvanceOk pol 0 10 10 cert pref suffix true = false ∧
      checkpointAdvanceCode pol 0 10 10 cert pref suffix true = .prefixSealPosteriorCorruption := by
  let pol : AdaptiveHorizonPolicy := { minUnbond := 4, maxLinkChurn := 30, maxTotalChurn := 60 }
  let l0 : AdaptiveHandoffLink := { link := mkWitnessHandoffLink 0 2, unbondingHorizon := 4, linkChurn := 20 }
  let l1 : AdaptiveHandoffLink := { link := mkWitnessHandoffLink 8 10, unbondingHorizon := 6, linkChurn := 20 }
  let cert : CheckpointAdvanceCert := {
    oldCheckpointEpoch := 0, newCheckpointEpoch := 6, certifiedAtEpoch := 7,
    quorumSignatures := 3, quorumThreshold := 3, rosterSize := 4,
    prefixVerified := true, sealedPrefixChurn := 20,
    prefixDigestHash := 101, compactedAnchorHash := 202
  }
  refine ⟨pol, cert, [l0], [l1], ?_, ?_, ?_⟩
  · refine ⟨l0, by simp, ?_⟩
    unfold linkPosteriorCorruptible
    decide
  · decide
  · decide

/-! ### T17.2 — Churn-Budget Renewal & Effective-Horizon Re-Anchoring Completeness -/

theorem T17_2_compacted_churn_resets_to_suffix
    (pref suffix : List AdaptiveHandoffLink) :
    compactedTotalChurn pref suffix = totalChurn suffix := rfl

theorem T17_2_compacted_deadline_reanchored_to_suffix
    (newBase : Nat) (pref suffix : List AdaptiveHandoffLink) :
    compactedEffectiveDeadline newBase pref suffix = effectiveDeadline newBase suffix := rfl

theorem T17_2_compaction_strictly_improves_or_preserves_deadline
    (base : Nat) (pref suffix : List AdaptiveHandoffLink) :
    effectiveDeadline base (pref ++ suffix) ≤ compactedEffectiveDeadline base pref suffix := by
  exact effectiveDeadline_suffix_ge_full base pref suffix

theorem T17_2_compaction_strictly_reduces_churn_when_prefix_positive
    (pref suffix : List AdaptiveHandoffLink) (hpos : totalChurn pref > 0) :
    compactedTotalChurn pref suffix < totalChurn (pref ++ suffix) := by
  rw [compactedTotalChurn, totalChurn_append]
  omega

theorem T17_2_valid_compaction_completeness
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink)
    (wsAllowed : Bool)
    (hpref : prefixCompactionOk pol priorAnchor currentEpoch cert pref = true)
    (hsuf : chainAdaptiveOk pol targetEpoch currentEpoch suffix = true)
    (hws : wsAllowed = true) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = true ∧
    checkpointAdvanceCode pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = .ok := by
  have hok : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = true := by
    simp [checkpointAdvanceOk, hpref, hsuf, hws]
  refine ⟨hok, ?_⟩
  simp only [prefixCompactionOk, Bool.and_eq_true, decide_eq_true_eq] at hpref
  rcases hpref with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNe, hQ⟩, hPv⟩, hMin⟩, hFl⟩, hLc⟩, hTc⟩, hSc⟩, hOld⟩, hNew⟩, hCertLo⟩, hCertHi⟩, hSeal⟩
  have hEmptyFalse : pref.isEmpty = false := by
    cases hb : pref.isEmpty <;> simp_all
  have hAnyFloorFalse : pref.any (fun l => decide (l.unbondingHorizon < pol.minUnbond)) = false := by
    rw [Bool.eq_false_iff]
    intro hAny
    rw [list_any_true_iff] at hAny
    rcases hAny with ⟨l, hl, hlt⟩
    rw [list_all_mem_iff] at hFl
    have hge := hFl l hl
    simp only [decide_eq_true_eq] at hlt hge
    omega
  have hAnyChurnFalse : pref.any (fun l => decide (l.linkChurn > pol.maxLinkChurn)) = false := by
    rw [Bool.eq_false_iff]
    intro hAny
    rw [list_any_true_iff] at hAny
    rcases hAny with ⟨l, hl, hgt⟩
    rw [list_all_mem_iff] at hLc
    have hle := hLc l hl
    simp only [decide_eq_true_eq] at hgt hle
    omega
  have hAnySealFalse : pref.any (fun l => decide (cert.certifiedAtEpoch > linkDeadline l)) = false := by
    rw [Bool.eq_false_iff]
    intro hAny
    rw [list_any_true_iff] at hAny
    rcases hAny with ⟨l, hl, hgt⟩
    rw [list_all_mem_iff] at hSeal
    have hle := hSeal l hl
    simp only [decide_eq_true_eq] at hgt hle
    omega
  have hTcFalse : decide (totalChurn pref > pol.maxTotalChurn) = false := by
    simp [decide_eq_false_iff_not]; omega
  have hScFalse : decide (cert.sealedPrefixChurn ≠ totalChurn pref) = false := by
    simp [hSc]
  have hOldFalse : decide (cert.oldCheckpointEpoch ≠ priorAnchor) = false := by
    simp [hOld]
  have hNewFalse : decide (cert.newCheckpointEpoch ≤ cert.oldCheckpointEpoch) = false := by
    simp [decide_eq_false_iff_not]; omega
  have hCertLoFalse : decide (cert.certifiedAtEpoch < cert.newCheckpointEpoch) = false := by
    simp [decide_eq_false_iff_not]; omega
  have hCertHiFalse : decide (cert.certifiedAtEpoch > currentEpoch) = false := by
    simp [decide_eq_false_iff_not]; omega
  have hMinTrue : decide (pol.minUnbond > 0) = true := by
    simp [decide_eq_true_eq]; omega
  unfold checkpointAdvanceCode
  simp [hEmptyFalse, hQ, hPv, hMinTrue, hAnyFloorFalse, hAnyChurnFalse,
        hTcFalse, hScFalse, hOldFalse, hNewFalse, hCertLoFalse, hCertHiFalse,
        hAnySealFalse, hsuf, hws]

theorem T17_2_suffix_slashability_preserved
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (cert : CheckpointAdvanceCert) (pref suffix : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hok : checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch cert pref suffix wsAllowed = true) :
    ∀ l ∈ suffix,
      perLinkSlashable targetEpoch l ∧
      perLinkSlashable currentEpoch l ∧
      l.unbondingHorizon ≥ pol.minUnbond ∧
      l.linkChurn ≤ pol.maxLinkChurn := by
  simp only [checkpointAdvanceOk, chainAdaptiveOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨_, ⟨⟨_, hAll⟩, _⟩⟩, _⟩
  rw [list_all_mem_iff] at hAll
  intro l hl
  have h := hAll l hl
  simp only [linkAdaptiveOk, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨_, hFl⟩, hLc⟩, hTgt⟩, hCur⟩
  unfold linkDeadline at hTgt hCur
  refine ⟨?_, ?_, hFl, hLc⟩ <;> (unfold perLinkSlashable; omega)

/-- Concrete liveness witness for T17.2:
    Under sustained multi-epoch churn, the uncompacted chain pref ++ suffix EXCEEDS
    maxTotalChurn (80 > 60) AND has an expired prefix deadline (targetEpoch 10 > 6),
    causing uncompacted AC-16 (chainAdaptiveOk) to reject.
    With a valid quorum-certified checkpoint advance sealed at epoch 5 (<= prefix deadline 6),
    AC-17 resets cumulative churn to totalChurn suffix = 40 <= 60, re-anchors D(suffix) to 12 >= 10,
    and accepts with zero retired-key exposure! -/
theorem T17_2_sustained_churn_liveness_witness :
    ∃ (pol : AdaptiveHorizonPolicy) (cert : CheckpointAdvanceCert)
      (pref suffix : List AdaptiveHandoffLink),
      totalChurn (pref ++ suffix) > pol.maxTotalChurn ∧
      effectiveDeadline 20 (pref ++ suffix) < 10 ∧
      chainAdaptiveOk pol 10 10 (pref ++ suffix) = false ∧
      compactedTotalChurn pref suffix ≤ pol.maxTotalChurn ∧
      compactedEffectiveDeadline 20 pref suffix ≥ 10 ∧
      checkpointAdvanceOk pol 0 10 10 cert pref suffix true = true ∧
      checkpointAdvanceCode pol 0 10 10 cert pref suffix true = .ok := by
  let pol : AdaptiveHorizonPolicy := { minUnbond := 4, maxLinkChurn := 30, maxTotalChurn := 60 }
  let p0 : AdaptiveHandoffLink := { link := mkWitnessHandoffLink 0 2, unbondingHorizon := 6, linkChurn := 20 }
  let p1 : AdaptiveHandoffLink := { link := mkWitnessHandoffLink 2 4, unbondingHorizon := 6, linkChurn := 20 }
  let s0 : AdaptiveHandoffLink := { link := mkWitnessHandoffLink 4 7, unbondingHorizon := 8, linkChurn := 20 }
  let s1 : AdaptiveHandoffLink := { link := mkWitnessHandoffLink 7 10, unbondingHorizon := 8, linkChurn := 20 }
  let cert : CheckpointAdvanceCert := {
    oldCheckpointEpoch := 0, newCheckpointEpoch := 4, certifiedAtEpoch := 5,
    quorumSignatures := 3, quorumThreshold := 3, rosterSize := 4,
    prefixVerified := true, sealedPrefixChurn := 40,
    prefixDigestHash := 301, compactedAnchorHash := 401
  }
  refine ⟨pol, cert, [p0, p1], [s0, s1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem T17_2_multi_epoch_inductive_renewal
    (pol : AdaptiveHorizonPolicy) (c : Nat) (hc : c ≤ pol.maxTotalChurn) :
    ∀ k : Nat, ∀ suffix : List AdaptiveHandoffLink,
      totalChurn suffix = c →
      ∀ pref : List AdaptiveHandoffLink,
        totalChurn pref = k * c →
        compactedTotalChurn pref suffix ≤ pol.maxTotalChurn := by
  intro k suffix hsuf pref _
  rw [compactedTotalChurn, hsuf]
  exact hc

/-! ### T17.3 — Cross-Verifier Compaction Consistency & Tamper-Evident Advance Certificate Agreement -/

theorem T17_3_cross_verifier_agreement_sound
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink)
    (hcons : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = true) :
    certA = certB ∧
    prefA = prefB ∧
    suffixA = suffixB ∧
    certA.compactedAnchorHash = certB.compactedAnchorHash ∧
    certA.prefixDigestHash = certB.prefixDigestHash ∧
    certA.newCheckpointEpoch = certB.newCheckpointEpoch ∧
    certA.sealedPrefixChurn = certB.sealedPrefixChurn := by
  simp only [crossVerifierCompactionConsistent, Bool.and_eq_true, decide_eq_true_eq] at hcons
  rcases hcons with ⟨⟨hC, hP⟩, hS⟩
  subst hC; subst hP; subst hS
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem T17_3_deterministic_verdict_agreement
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hcons : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = true) :
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch certA prefA suffixA wsAllowed =
    checkpointAdvanceOk pol priorAnchor targetEpoch currentEpoch certB prefB suffixB wsAllowed ∧
    checkpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA prefA suffixA wsAllowed =
    checkpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certB prefB suffixB wsAllowed := by
  have h := T17_3_cross_verifier_agreement_sound certA certB prefA prefB suffixA suffixB hcons
  rcases h with ⟨hC, hP, hS, _⟩
  subst hC; subst hP; subst hS
  exact ⟨rfl, rfl⟩

theorem T17_3_reject_divergent_anchor_hash
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hdiv : certA.compactedAnchorHash ≠ certB.compactedAnchorHash) :
    allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = false ∧
    jointCheckpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = .crossVerifierCompactionDivergence := by
  have hne : certA ≠ certB := fun heq => hdiv (congrArg CheckpointAdvanceCert.compactedAnchorHash heq)
  have hcf : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = false := by
    simp [crossVerifierCompactionConsistent, hne]
  simp [allowJointCheckpointAdvance, jointCheckpointAdvanceCode, hcf]

theorem T17_3_reject_divergent_prefix_digest
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hdiv : certA.prefixDigestHash ≠ certB.prefixDigestHash) :
    allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = false ∧
    jointCheckpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = .crossVerifierCompactionDivergence := by
  have hne : certA ≠ certB := fun heq => hdiv (congrArg CheckpointAdvanceCert.prefixDigestHash heq)
  have hcf : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = false := by
    simp [crossVerifierCompactionConsistent, hne]
  simp [allowJointCheckpointAdvance, jointCheckpointAdvanceCode, hcf]

theorem T17_3_reject_divergent_new_epoch
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hdiv : certA.newCheckpointEpoch ≠ certB.newCheckpointEpoch) :
    allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = false ∧
    jointCheckpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = .crossVerifierCompactionDivergence := by
  have hne : certA ≠ certB := fun heq => hdiv (congrArg CheckpointAdvanceCert.newCheckpointEpoch heq)
  have hcf : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = false := by
    simp [crossVerifierCompactionConsistent, hne]
  simp [allowJointCheckpointAdvance, jointCheckpointAdvanceCode, hcf]

theorem T17_3_reject_divergent_sealed_churn
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hdiv : certA.sealedPrefixChurn ≠ certB.sealedPrefixChurn) :
    allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = false ∧
    jointCheckpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = .crossVerifierCompactionDivergence := by
  have hne : certA ≠ certB := fun heq => hdiv (congrArg CheckpointAdvanceCert.sealedPrefixChurn heq)
  have hcf : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = false := by
    simp [crossVerifierCompactionConsistent, hne]
  simp [allowJointCheckpointAdvance, jointCheckpointAdvanceCode, hcf]

theorem T17_3_reject_divergent_prefix_links
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hdiv : prefA ≠ prefB) :
    allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = false ∧
    jointCheckpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = .crossVerifierCompactionDivergence := by
  have hcf : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = false := by
    simp [crossVerifierCompactionConsistent, hdiv]
  simp [allowJointCheckpointAdvance, jointCheckpointAdvanceCode, hcf]

theorem T17_3_reject_divergent_suffix_links
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hdiv : suffixA ≠ suffixB) :
    allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = false ∧
    jointCheckpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = .crossVerifierCompactionDivergence := by
  have hcf : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB = false := by
    simp [crossVerifierCompactionConsistent, hdiv]
  simp [allowJointCheckpointAdvance, jointCheckpointAdvanceCode, hcf]

theorem T17_3_end_to_end_compaction_noninterference
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hallow : allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = true) :
    certA = certB ∧
    prefA = prefB ∧
    suffixA = suffixB ∧
    (∀ l ∈ prefA, perLinkSlashable certA.certifiedAtEpoch l) ∧
    (∀ l ∈ suffixA, perLinkSlashable targetEpoch l ∧ perLinkSlashable currentEpoch l) ∧
    compactedTotalChurn prefA suffixA ≤ pol.maxTotalChurn ∧
    wsAllowed = true := by
  simp only [allowJointCheckpointAdvance, Bool.and_eq_true] at hallow
  rcases hallow with ⟨⟨hOkA, _⟩, hCons⟩
  have hAg := T17_3_cross_verifier_agreement_sound certA certB prefA prefB suffixA suffixB hCons
  have hPref := T17_1_prefix_seal_prevents_posterior_corruption
    pol priorAnchor targetEpoch currentEpoch certA prefA suffixA wsAllowed hOkA
  have hSuf := T17_2_suffix_slashability_preserved
    pol priorAnchor targetEpoch currentEpoch certA prefA suffixA wsAllowed hOkA
  simp only [checkpointAdvanceOk, chainAdaptiveOk, Bool.and_eq_true, decide_eq_true_eq] at hOkA
  rcases hOkA with ⟨⟨_, ⟨_, hSufChurn⟩⟩, hWs⟩
  refine ⟨hAg.1, hAg.2.1, hAg.2.2.1, ?_, ?_, hSufChurn, hWs⟩
  · intro l hl; exact (hPref.1 l hl).1
  · intro l hl; exact ⟨(hSuf l hl).1, (hSuf l hl).2.1⟩

theorem T17_3_joint_code_ok_iff_allow
    (pol : AdaptiveHorizonPolicy) (priorAnchor targetEpoch currentEpoch : Nat)
    (certA certB : CheckpointAdvanceCert)
    (prefA prefB suffixA suffixB : List AdaptiveHandoffLink) (wsAllowed : Bool) :
    jointCheckpointAdvanceCode pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = .ok ↔
    allowJointCheckpointAdvance pol priorAnchor targetEpoch currentEpoch certA certB prefA prefB suffixA suffixB wsAllowed = true := by
  constructor
  · intro hcode
    unfold jointCheckpointAdvanceCode at hcode
    cases hcons : crossVerifierCompactionConsistent certA certB prefA prefB suffixA suffixB
    · simp [hcons] at hcode
    · simp [hcons] at hcode
      have hAg := T17_3_cross_verifier_agreement_sound certA certB prefA prefB suffixA suffixB hcons
      rcases hAg with ⟨hC, hP, hS, _⟩
      subst hC; subst hP; subst hS
      unfold checkpointAdvanceCode at hcode
      split at hcode <;> try contradiction
      rename_i hEmpty
      split at hcode <;> try contradiction
      rename_i hQ
      split at hcode <;> try contradiction
      rename_i hPv
      split at hcode <;> try contradiction
      rename_i hMinFl
      split at hcode <;> try contradiction
      rename_i hLc
      split at hcode <;> try contradiction
      rename_i hTc
      split at hcode <;> try contradiction
      rename_i hSc
      split at hcode <;> try contradiction
      rename_i hOldNew
      split at hcode <;> try contradiction
      rename_i hCert
      split at hcode <;> try contradiction
      rename_i hSeal
      split at hcode <;> try contradiction
      rename_i hSufWs
      simp only [Bool.not_eq_true'] at hEmpty hQ hPv
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hMinFl hOldNew hCert hSufWs
      have hFlAll : prefA.all (fun l => decide (l.unbondingHorizon ≥ pol.minUnbond)) = true := by
        rw [list_all_mem_iff]
        intro l hl
        simp only [decide_eq_true_eq]
        by_cases hge : l.unbondingHorizon ≥ pol.minUnbond
        · exact hge
        · exfalso
          have hlt : l.unbondingHorizon < pol.minUnbond := by omega
          have hany : prefA.any (fun l => decide (l.unbondingHorizon < pol.minUnbond)) = true := by
            rw [list_any_true_iff]
            exact ⟨l, hl, by simp [hlt]⟩
          exact hMinFl.2 hany
      have hLcAll : prefA.all (fun l => decide (l.linkChurn ≤ pol.maxLinkChurn)) = true := by
        rw [list_all_mem_iff]
        intro l hl
        simp only [decide_eq_true_eq]
        by_cases hle : l.linkChurn ≤ pol.maxLinkChurn
        · exact hle
        · exfalso
          have hgt : l.linkChurn > pol.maxLinkChurn := by omega
          have hany : prefA.any (fun l => decide (l.linkChurn > pol.maxLinkChurn)) = true := by
            rw [list_any_true_iff]
            exact ⟨l, hl, by simp [hgt]⟩
          exact hLc hany
      have hSealAll : prefA.all (fun l => decide (certA.certifiedAtEpoch ≤ linkDeadline l)) = true := by
        rw [list_all_mem_iff]
        intro l hl
        simp only [decide_eq_true_eq]
        by_cases hle : certA.certifiedAtEpoch ≤ linkDeadline l
        · exact hle
        · exfalso
          have hgt : certA.certifiedAtEpoch > linkDeadline l := by omega
          have hany : prefA.any (fun l => decide (certA.certifiedAtEpoch > linkDeadline l)) = true := by
            rw [list_any_true_iff]
            exact ⟨l, hl, by simp [hgt]⟩
          exact hSeal hany
      have hMinPos : decide (pol.minUnbond > 0) = true := by
        cases hm : decide (pol.minUnbond > 0)
        · exfalso; exact hMinFl.1 (by simp [hm])
        · rfl
      have hTcLe : decide (totalChurn prefA ≤ pol.maxTotalChurn) = true := by
        simp only [decide_eq_true_eq] at hTc ⊢; omega
      have hScEq : decide (certA.sealedPrefixChurn = totalChurn prefA) = true := by
        simp only [decide_eq_true_eq] at hSc ⊢; omega
      have hOldEq : decide (certA.oldCheckpointEpoch = priorAnchor) = true := by
        have := hOldNew.1; simp only [decide_eq_true_eq] at this ⊢; omega
      have hNewGt : decide (certA.newCheckpointEpoch > certA.oldCheckpointEpoch) = true := by
        have := hOldNew.2; simp only [decide_eq_true_eq] at this ⊢; omega
      have hCertLo : decide (certA.certifiedAtEpoch ≥ certA.newCheckpointEpoch) = true := by
        have := hCert.1; simp only [decide_eq_true_eq] at this ⊢; omega
      have hCertHi : decide (certA.certifiedAtEpoch ≤ currentEpoch) = true := by
        have := hCert.2; simp only [decide_eq_true_eq] at this ⊢; omega
      have hSufTrue : chainAdaptiveOk pol targetEpoch currentEpoch suffixA = true := by
        cases hs : chainAdaptiveOk pol targetEpoch currentEpoch suffixA
        · exfalso; exact hSufWs.1 (by simp [hs])
        · rfl
      have hWsTrue : wsAllowed = true := by
        cases hw : wsAllowed
        · exfalso; exact hSufWs.2 (by simp [hw])
        · rfl
      have hQTrue : quorumCertified certA = true := by
        cases hqb : quorumCertified certA <;> simp_all
      have hPvTrue : certA.prefixVerified = true := by
        cases hpvb : certA.prefixVerified <;> simp_all
      have hEmptyFalse : (!prefA.isEmpty) = true := by
        cases heb : prefA.isEmpty <;> simp_all
      have hPrefOk : prefixCompactionOk pol priorAnchor currentEpoch certA prefA = true := by
        simp [prefixCompactionOk, hEmptyFalse, hQTrue, hPvTrue, hMinPos,
              hFlAll, hLcAll, hTcLe, hScEq, hOldEq, hNewGt, hCertLo, hCertHi, hSealAll]
      simp [allowJointCheckpointAdvance, checkpointAdvanceOk, hPrefOk, hSufTrue, hWsTrue, hcons]
  · intro hallow
    simp only [allowJointCheckpointAdvance, Bool.and_eq_true] at hallow
    rcases hallow with ⟨⟨hOkA, _⟩, hCons⟩
    unfold jointCheckpointAdvanceCode
    simp [hCons]
    simp only [checkpointAdvanceOk, Bool.and_eq_true] at hOkA
    rcases hOkA with ⟨⟨hPref, hSuf⟩, hWs⟩
    exact (T17_2_valid_compaction_completeness
      pol priorAnchor targetEpoch currentEpoch certA prefA suffixA wsAllowed hPref hSuf hWs).2

end AC.CheckpointAdvance
