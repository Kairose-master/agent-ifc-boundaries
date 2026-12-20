/-
  AC.EquivocationQuorumClock — Equivocation-Resistant Signed Timestamp Samples &
  Cross-Verifier Median Agreement in Quorum Clocks (H-34, AC-12).

  Extends AC.ByzantineQuorumClock (H-32, AC-11) from a single verifier to two
  honest verifiers receiving signed timestamp samples bound to
  (signerId, seq, epoch, timestamp, sigValid) plus an echo/consistency view.

  Theorems:
    T12.1 — Equivocation Split-Brain & Stale-Replay Counterexamples under B2.
    T12.2 — Cross-Verifier Median Agreement & Stale-Replay Noninterference under B3.
    T12.3 — Honest Unanimous Completeness, Outlier Liveness & Partition Locality.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.ByzantineQuorumClock

namespace AC.EquivocationQuorumClock

open AC
open AC.FederatedEpoch
open AC.GossipEclipse
open AC.ClockSkewLease
open AC.ByzantineQuorumClock

structure SignedSample where
  signer   : SignerId
  seq      : Nat
  epoch    : Nat
  ts       : Tick
  sigValid : Bool
deriving DecidableEq, Repr

def toSignerSample (s : SignedSample) : SignerSample :=
  ⟨s.signer, s.ts⟩

def sortedSampleTimestamps (samples : List SignedSample) : List Nat :=
  insertionSort (samples.map (·.ts))

def sampleMedian (samples : List SignedSample) : Nat :=
  (sortedSampleTimestamps samples).getD ((samples.length - 1) / 2) 0

def sampleDispersion (samples : List SignedSample) (f : Nat) : Option Nat :=
  let s := sortedSampleTimestamps samples
  let n := s.length
  if n = 0 ∨ n - 1 - f < f then none
  else some (s.getD (n - 1 - f) 0 - s.getD f 0)

def sampleDispersionCapped (samples : List SignedSample) (f maxSkew : Nat) : Bool :=
  match sampleDispersion samples f with
  | none => false
  | some d => decide (d ≤ 2 * maxSkew)

def distinctSampleSigners (samples : List SignedSample) : Bool :=
  decide (samples.map (·.signer)).Nodup

def allSigsValid (samples : List SignedSample) : Bool :=
  samples.all (·.sigValid)

def allSeqBound (samples : List SignedSample) (expectedSeq : Nat) : Bool :=
  samples.all (fun s => decide (s.seq = expectedSeq))

def allEpochBound (samples : List SignedSample) (expectedEpoch : Nat) : Bool :=
  samples.all (fun s => decide (s.epoch = expectedEpoch))

def equivocationPair (s1 s2 : SignedSample) : Bool :=
  decide (s1.signer = s2.signer ∧ s1.seq = s2.seq ∧ s1.epoch = s2.epoch ∧ s1.ts ≠ s2.ts)

def hasEquivocation (samples : List SignedSample) : Bool :=
  samples.any (fun s1 => samples.any (fun s2 => equivocationPair s1 s2))

abbrev SampleTuple := Nat × Nat × Nat × Nat

def sampleTuple (s : SignedSample) : SampleTuple :=
  (s.signer, s.seq, s.epoch, s.ts)

def tupleLe (a b : SampleTuple) : Bool :=
  if a.1 < b.1 then true
  else if b.1 < a.1 then false
  else if a.2.1 < b.2.1 then true
  else if b.2.1 < a.2.1 then false
  else if a.2.2.1 < b.2.2.1 then true
  else if b.2.2.1 < a.2.2.1 then false
  else decide (a.2.2.2 ≤ b.2.2.2)

def insertTuple (x : SampleTuple) : List SampleTuple → List SampleTuple
  | [] => [x]
  | y :: ys => if tupleLe x y then x :: y :: ys else y :: insertTuple x ys

def sortTuples : List SampleTuple → List SampleTuple
  | [] => []
  | x :: xs => insertTuple x (sortTuples xs)

def canonicalTuples (samples : List SignedSample) : List SampleTuple :=
  sortTuples (samples.map sampleTuple)

def viewsEchoConsistent (viewA viewB : List SignedSample) : Bool :=
  decide (canonicalTuples viewA = canonicalTuples viewB)

/-! ### Sorting & Permutation Lemmas -/

theorem insertTuple_perm (x : SampleTuple) (l : List SampleTuple) :
    (insertTuple x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertTuple]
  | cons y ys ih =>
    unfold insertTuple
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem sortTuples_perm (l : List SampleTuple) : (sortTuples l).Perm l := by
  induction l with
  | nil => simp [sortTuples]
  | cons x xs ih => exact (insertTuple_perm x _).trans (ih.cons x)

theorem canonicalTuples_perm (samples : List SignedSample) :
    (canonicalTuples samples).Perm (samples.map sampleTuple) :=
  sortTuples_perm _

theorem sorted_perm_eq : ∀ {l1 l2 : List Nat},
    l1.Pairwise (· ≤ ·) → l2.Pairwise (· ≤ ·) → l1.Perm l2 → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hperm => by
    have := hperm.length_eq
    simp at this
  | _ :: _, [], _, _, hperm => by
    have := hperm.length_eq
    simp at this
  | a :: as, b :: bs, ha, hb, hperm => by
    have hab : a ≤ b := by
      have hmem : b ∈ a :: as := hperm.symm.mem_iff.mp (by simp)
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp ha).1 b hmem'
    have hba : b ≤ a := by
      have hmem : a ∈ b :: bs := hperm.mem_iff.mp (by simp)
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp hb).1 a hmem'
    have heq : a = b := Nat.le_antisymm hab hba
    subst heq
    have hperm' : as.Perm bs := (List.perm_cons a).mp hperm
    exact congrArg (a :: ·) (sorted_perm_eq (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2 hperm')

theorem insertionSort_eq_of_perm {l1 l2 : List Nat} (h : l1.Perm l2) :
    insertionSort l1 = insertionSort l2 :=
  sorted_perm_eq (insertionSort_sorted l1) (insertionSort_sorted l2)
    ((insertionSort_perm l1).trans (h.trans (insertionSort_perm l2).symm))

theorem viewsEchoConsistent_ts_perm {viewA viewB : List SignedSample}
    (h : viewsEchoConsistent viewA viewB = true) :
    (viewA.map (·.ts)).Perm (viewB.map (·.ts)) := by
  have heq : canonicalTuples viewA = canonicalTuples viewB := of_decide_eq_true h
  have hp1 : (viewA.map sampleTuple).Perm (canonicalTuples viewA) := (canonicalTuples_perm viewA).symm
  have hp2 : (canonicalTuples viewB).Perm (viewB.map sampleTuple) := canonicalTuples_perm viewB
  have hpt : (viewA.map sampleTuple).Perm (viewB.map sampleTuple) := hp1.trans (heq ▸ hp2)
  have hpm := hpt.map (fun t : SampleTuple => t.2.2.2)
  have hA : (viewA.map sampleTuple).map (fun t : SampleTuple => t.2.2.2) = viewA.map (·.ts) := by
    induction viewA with
    | nil => rfl
    | cons x xs ih => simp [sampleTuple]
  have hB : (viewB.map sampleTuple).map (fun t : SampleTuple => t.2.2.2) = viewB.map (·.ts) := by
    induction viewB with
    | nil => rfl
    | cons x xs ih => simp [sampleTuple]
  rw [hA, hB] at hpm
  exact hpm

theorem viewsEchoConsistent_length_eq {viewA viewB : List SignedSample}
    (h : viewsEchoConsistent viewA viewB = true) :
    viewA.length = viewB.length := by
  have hp := viewsEchoConsistent_ts_perm h
  have hl := hp.length_eq
  simpa using hl

theorem T12_2_views_consistent_implies_sorted_ts_eq {viewA viewB : List SignedSample}
    (h : viewsEchoConsistent viewA viewB = true) :
    sortedSampleTimestamps viewA = sortedSampleTimestamps viewB :=
  insertionSort_eq_of_perm (viewsEchoConsistent_ts_perm h)

theorem T12_2_cross_verifier_median_agreement {viewA viewB : List SignedSample}
    (h : viewsEchoConsistent viewA viewB = true) :
    sampleMedian viewA = sampleMedian viewB := by
  unfold sampleMedian
  rw [T12_2_views_consistent_implies_sorted_ts_eq h, viewsEchoConsistent_length_eq h]

theorem T12_2_cross_verifier_dispersion_agreement {viewA viewB : List SignedSample}
    (f : Nat) (h : viewsEchoConsistent viewA viewB = true) :
    sampleDispersion viewA f = sampleDispersion viewB f := by
  unfold sampleDispersion
  rw [T12_2_views_consistent_implies_sorted_ts_eq h]

theorem T12_2_cross_verifier_dispersion_capped_agreement {viewA viewB : List SignedSample}
    (f maxSkew : Nat) (h : viewsEchoConsistent viewA viewB = true) :
    sampleDispersionCapped viewA f maxSkew = sampleDispersionCapped viewB f maxSkew := by
  unfold sampleDispersionCapped
  rw [T12_2_cross_verifier_dispersion_agreement f h]

theorem viewsEchoConsistent_symm {viewA viewB : List SignedSample} :
    viewsEchoConsistent viewA viewB = viewsEchoConsistent viewB viewA := by
  unfold viewsEchoConsistent
  by_cases h : canonicalTuples viewA = canonicalTuples viewB
  · simp [h]
  · have h' : canonicalTuples viewB ≠ canonicalTuples viewA := fun heq => h heq.symm
    simp [h, h']

theorem viewsEchoConsistent_refl (view : List SignedSample) :
    viewsEchoConsistent view view = true := by
  simp [viewsEchoConsistent]

theorem hasEquivocation_perm {l1 l2 : List SignedSample} (h : l1.Perm l2) :
    hasEquivocation l1 = hasEquivocation l2 := by
  unfold hasEquivocation
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨s1, hs1, s2, hs2, heq⟩
    exact ⟨s1, h.mem_iff.mp hs1, s2, h.mem_iff.mp hs2, heq⟩
  · rintro ⟨s1, hs1, s2, hs2, heq⟩
    exact ⟨s1, h.symm.mem_iff.mp hs1, s2, h.symm.mem_iff.mp hs2, heq⟩

theorem hasEquivocation_swap_views (viewA viewB echo : List SignedSample) :
    hasEquivocation (viewA ++ viewB ++ echo) = hasEquivocation (viewB ++ viewA ++ echo) := by
  apply hasEquivocation_perm
  exact (List.perm_append_comm.append_right echo)

/-! ### Single-Verifier B2 Model (H-32 without Binding / Equivocation / Echo) -/

def allowSingleVerifierB2
    (samples : List SignedSample)
    (f nowTick deltaMax maxSkew wmLeaseTtl hbTtl : Nat) : Bool :=
  let med := sampleMedian samples
  decide (samples.length ≥ 3 * f + 1) &&
  decide (deltaMax ≤ maxSkew) &&
  sampleDispersionCapped samples f maxSkew &&
  skewLeaseFresh med wmLeaseTtl nowTick deltaMax &&
  skewLeaseFresh med hbTtl nowTick deltaMax

/-! ### Full B3 AC-12 Reference Monitor -/

def allowEquivQuorumClock
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark)
    (hb : QuorumHeartbeat)
    (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy)
    (d : Digest) : Bool :=
  wm.sigValid &&
  hb.quorumValid &&
  allSigsValid viewA &&
  allSigsValid viewB &&
  allSeqBound viewA expectedSeq &&
  allSeqBound viewB expectedSeq &&
  allEpochBound viewA expectedEpoch &&
  allEpochBound viewB expectedEpoch &&
  distinctSampleSigners viewA &&
  distinctSampleSigners viewB &&
  !hasEquivocation (viewA ++ viewB ++ echo) &&
  viewsEchoConsistent viewA viewB &&
  decide (viewA.length ≥ 3 * f + 1) &&
  decide (viewB.length ≥ 3 * f + 1) &&
  skewBounded deltaMax maxSkew &&
  sampleDispersionCapped viewA f maxSkew &&
  sampleDispersionCapped viewB f maxSkew &&
  skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax &&
  skewLeaseFresh (sampleMedian viewB) wm.leaseTtl nowTick deltaMax &&
  skewLeaseFresh (sampleMedian viewA) hb.hbTtl nowTick deltaMax &&
  skewLeaseFresh (sampleMedian viewB) hb.hbTtl nowTick deltaMax &&
  watermarkMonotonic wm minWmSeq &&
  heartbeatMonotonic hb minHbSeq &&
  d.all (entryAllowed (effectiveEclipseView localView wm hb) clr)

/-! ### T12.1 — Equivocation Split-Brain & Stale-Replay Counterexamples under B2 -/

theorem T12_1_equivocation_split_brain_counterexample :
    ∃ (viewA viewB : List SignedSample),
      sampleMedian viewA = 96 ∧
      sampleMedian viewB = 70 ∧
      sampleMedian viewA ≠ sampleMedian viewB ∧
      allowSingleVerifierB2 viewA 1 100 5 5 20 20 = true ∧
      allowSingleVerifierB2 viewB 1 100 5 5 20 20 = false ∧
      hasEquivocation (viewA ++ viewB) = true := by
  refine ⟨
    [⟨1, 10, 3, 70, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 3, 97, true⟩, ⟨4, 10, 3, 98, true⟩],
    [⟨1, 10, 3, 70, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 3, 97, true⟩, ⟨4, 10, 3, 10, true⟩],
    ?_⟩
  decide

theorem T12_1_forward_equivocation_split_brain_counterexample :
    ∃ (viewA viewB : List SignedSample),
      sampleMedian viewA = 98 ∧
      sampleMedian viewB = 108 ∧
      sampleMedian viewA ≠ sampleMedian viewB ∧
      allowSingleVerifierB2 viewA 1 100 5 5 20 20 = true ∧
      allowSingleVerifierB2 viewB 1 100 5 5 20 20 = false ∧
      hasEquivocation (viewA ++ viewB) = true := by
  refine ⟨
    [⟨1, 10, 3, 97, true⟩, ⟨2, 10, 3, 108, true⟩, ⟨3, 10, 3, 109, true⟩, ⟨4, 10, 3, 98, true⟩],
    [⟨1, 10, 3, 97, true⟩, ⟨2, 10, 3, 108, true⟩, ⟨3, 10, 3, 109, true⟩, ⟨4, 10, 3, 200, true⟩],
    ?_⟩
  decide

theorem T12_1_asymmetric_omission_split_brain_counterexample :
    ∃ (viewA viewB : List SignedSample),
      hasEquivocation (viewA ++ viewB) = false ∧
      viewsEchoConsistent viewA viewB = false ∧
      sampleMedian viewA ≠ sampleMedian viewB ∧
      allowSingleVerifierB2 viewA 1 100 5 5 20 20 = true ∧
      allowSingleVerifierB2 viewB 1 100 5 5 20 20 = false := by
  refine ⟨
    [⟨1, 10, 3, 70, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 3, 97, true⟩, ⟨4, 10, 3, 98, true⟩],
    [⟨1, 10, 3, 70, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 3, 97, true⟩, ⟨5, 10, 3, 10, true⟩],
    ?_⟩
  decide

theorem T12_1_stale_seq_replay_b2_accepts :
    ∃ (view : List SignedSample),
      allSeqBound view 10 = false ∧
      allowSingleVerifierB2 view 1 100 5 5 20 20 = true := by
  refine ⟨
    [⟨1, 10, 3, 95, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 3, 97, true⟩, ⟨4, 9, 3, 96, true⟩],
    ?_⟩
  decide

theorem T12_1_stale_epoch_replay_b2_accepts :
    ∃ (view : List SignedSample),
      allEpochBound view 3 = false ∧
      allowSingleVerifierB2 view 1 100 5 5 20 20 = true := by
  refine ⟨
    [⟨1, 10, 3, 95, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 2, 97, true⟩, ⟨4, 10, 3, 96, true⟩],
    ?_⟩
  decide

theorem T12_1_ballot_stuffing_b2_accepts :
    ∃ (view : List SignedSample),
      distinctSampleSigners view = false ∧
      allowSingleVerifierB2 view 1 100 5 5 20 20 = true := by
  refine ⟨
    [⟨1, 10, 3, 96, true⟩, ⟨1, 10, 3, 96, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 3, 97, true⟩],
    ?_⟩
  decide

/-! ### T12.2 — Fail-Closed Soundness, Cross-Verifier Agreement & Noninterference under B3 -/

theorem T12_2_equivocation_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : hasEquivocation (viewA ++ viewB ++ echo) = true) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  unfold allowEquivQuorumClock
  rw [h]
  simp

theorem T12_2_view_divergence_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : viewsEchoConsistent viewA viewB = false) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowEquivQuorumClock, h]

theorem T12_2_stale_seq_replay_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allSeqBound viewA expectedSeq = false ∨ allSeqBound viewB expectedSeq = false) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowEquivQuorumClock, h]

theorem T12_2_stale_epoch_replay_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allEpochBound viewA expectedEpoch = false ∨ allEpochBound viewB expectedEpoch = false) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowEquivQuorumClock, h]

theorem T12_2_ballot_stuffing_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : distinctSampleSigners viewA = false ∨ distinctSampleSigners viewB = false) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowEquivQuorumClock, h]

theorem T12_2_invalid_sample_sig_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allSigsValid viewA = false ∨ allSigsValid viewB = false) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowEquivQuorumClock, h]

theorem T12_2_forged_attestation_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : wm.sigValid = false ∨ hb.quorumValid = false) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowEquivQuorumClock, h]

theorem T12_2_quorum_underflow_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : viewA.length < 3 * f + 1 ∨ viewB.length < 3 * f + 1) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h
  · have h1 : decide (viewA.length ≥ 3 * f + 1) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp [allowEquivQuorumClock, h1]
  · have h2 : decide (viewB.length ≥ 3 * f + 1) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp [allowEquivQuorumClock, h2]

theorem T12_2_dispersion_exceeded_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : sampleDispersionCapped viewA f maxSkew = false ∨ sampleDispersionCapped viewB f maxSkew = false) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases h with h | h <;> simp [allowEquivQuorumClock, h]

theorem T12_2_stale_provenance_fail_closed
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) (e : ProvEntry)
    (hmem : e ∈ d)
    (hstale : e.sourceEpoch < effectiveEclipseView localView wm hb e.principal) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hall : d.all (entryAllowed (effectiveEclipseView localView wm hb) clr) = false := by
    rw [List.all_eq_false]
    refine ⟨e, hmem, ?_⟩
    unfold entryAllowed entryFresh
    have hnot : decide (effectiveEclipseView localView wm hb e.principal ≤ e.sourceEpoch) = false := by
      simp only [decide_eq_false_iff_not]; dsimp only [Epoch, Tick] at *; omega
    simp [hnot]
  simp [allowEquivQuorumClock, hall]

theorem T12_2_cross_verifier_decision_symmetry
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewB viewA echo localView wm hb minWmSeq minHbSeq clr d =
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d := by
  unfold allowEquivQuorumClock
  rw [hasEquivocation_swap_views, viewsEchoConsistent_symm]
  have swapAnd : ∀ (a b c : Bool), ((a && b) && c) = ((a && c) && b) := by decide
  simp only [Bool.and_assoc]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
    exact ⟨h1, h2, h4, h3, h6, h5, h8, h7, h10, h9, h11, h12, h14, h13, h15, h17, h16, h19, h18, h21, h20, h22, h23, h24⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
    exact ⟨h1, h2, h4, h3, h6, h5, h8, h7, h10, h9, h11, h12, h14, h13, h15, h17, h16, h19, h18, h21, h20, h22, h23, h24⟩

theorem T12_2_b3_noninterference_and_agreement
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hallow : allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    sampleMedian viewA = sampleMedian viewB ∧
    sampleDispersion viewA f = sampleDispersion viewB f ∧
    hasEquivocation (viewA ++ viewB ++ echo) = false ∧
    viewsEchoConsistent viewA viewB = true ∧
    allSigsValid viewA = true ∧
    allSeqBound viewA expectedSeq = true ∧
    allEpochBound viewA expectedEpoch = true ∧
    distinctSampleSigners viewA = true ∧
    viewA.length ≥ 3 * f + 1 ∧
    sampleDispersionCapped viewA f maxSkew = true ∧
    skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax = true ∧
    skewLeaseFresh (sampleMedian viewA) hb.hbTtl nowTick deltaMax = true ∧
    (∀ e ∈ d, entryAllowed (effectiveEclipseView localView wm hb) clr e = true) := by
  unfold allowEquivQuorumClock at hallow
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsigA⟩, _⟩, hseqA⟩, _⟩, hepA⟩, _⟩, hdistA⟩, _⟩, hnoeq⟩, hcons⟩, hqA⟩, _⟩, _⟩, hdispA⟩, _⟩, hwmA⟩, _⟩, hhbA⟩, _⟩, _⟩, _⟩, hall⟩
  exact ⟨T12_2_cross_verifier_median_agreement hcons,
         T12_2_cross_verifier_dispersion_agreement f hcons,
         hnoeq, hcons, hsigA, hseqA, hepA, hdistA, hqA, hdispA, hwmA, hhbA, hall⟩

theorem T12_2_honest_hull_bracketing_both_verifiers
    (viewA viewB : List SignedSample) (f lo hi : Nat)
    (hcons : viewsEchoConsistent viewA viewB = true)
    (hquor : quorumBoundOk (viewA.map toSignerSample) f = true)
    (hhull : honestHull (viewA.map toSignerSample) f lo hi) :
    lo ≤ sampleMedian viewA ∧ sampleMedian viewA ≤ hi ∧
    sampleMedian viewA = sampleMedian viewB := by
  have hmed_eq : sampleMedian viewA = sampleMedian viewB :=
    T12_2_cross_verifier_median_agreement hcons
  have hconv : sampleMedian viewA = trimmedMedian (viewA.map toSignerSample) := by
    unfold sampleMedian trimmedMedian sortedSampleTimestamps sortedAt toSignerSample
    simp [sortedTimestamps, List.map_map]
    rfl
  have hbr := T11_1_honest_hull_bracketing (viewA.map toSignerSample) f lo hi hquor hhull
  rw [← hconv] at hbr
  exact ⟨hbr.1, hbr.2, hmed_eq⟩

/-! ### T12.3 — Honest Unanimous Completeness, Outlier Liveness & Partition Locality -/

theorem T12_3_honest_unanimous_completeness
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hwsig : wm.sigValid = true)
    (hqsig : hb.quorumValid = true)
    (hsigA : allSigsValid viewA = true)
    (hsigB : allSigsValid viewB = true)
    (hseqA : allSeqBound viewA expectedSeq = true)
    (hseqB : allSeqBound viewB expectedSeq = true)
    (hepA : allEpochBound viewA expectedEpoch = true)
    (hepB : allEpochBound viewB expectedEpoch = true)
    (hdistA : distinctSampleSigners viewA = true)
    (hdistB : distinctSampleSigners viewB = true)
    (hnoeq : hasEquivocation (viewA ++ viewB ++ echo) = false)
    (hcons : viewsEchoConsistent viewA viewB = true)
    (hquor : viewA.length ≥ 3 * f + 1)
    (hskew : skewBounded deltaMax maxSkew = true)
    (hdisp : sampleDispersionCapped viewA f maxSkew = true)
    (hwmLease : skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax = true)
    (hhbLease : skewLeaseFresh (sampleMedian viewA) hb.hbTtl nowTick deltaMax = true)
    (hwmSeq : watermarkMonotonic wm minWmSeq = true)
    (hhbSeq : heartbeatMonotonic hb minHbSeq = true)
    (hdig : ∀ e ∈ d, entryAllowed (effectiveEclipseView localView wm hb) clr e = true) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  have hlenEq := viewsEchoConsistent_length_eq hcons
  have hmedEq := T12_2_cross_verifier_median_agreement hcons
  have hdispEq := T12_2_cross_verifier_dispersion_capped_agreement f maxSkew hcons
  have hquorB : viewB.length ≥ 3 * f + 1 := by omega
  have hdispB : sampleDispersionCapped viewB f maxSkew = true := by rw [← hdispEq, hdisp]
  have hwmB : skewLeaseFresh (sampleMedian viewB) wm.leaseTtl nowTick deltaMax = true := by rw [← hmedEq, hwmLease]
  have hhbB : skewLeaseFresh (sampleMedian viewB) hb.hbTtl nowTick deltaMax = true := by rw [← hmedEq, hhbLease]
  have hdigAll : d.all (entryAllowed (effectiveEclipseView localView wm hb) clr) = true :=
    List.all_eq_true.mpr hdig
  unfold allowEquivQuorumClock
  rw [hnoeq]
  simp [hwsig, hqsig, hsigA, hsigB, hseqA, hseqB, hepA, hepB,
        hdistA, hdistB, hcons, hquor, hquorB, hskew, hdisp, hdispB,
        hwmLease, hwmB, hhbLease, hhbB, hwmSeq, hhbSeq, hdigAll]

theorem T12_3_non_equivocating_outlier_liveness_witness :
    let viewA : List SignedSample :=
      [⟨1, 10, 3, 95, true⟩, ⟨2, 10, 3, 96, true⟩, ⟨3, 10, 3, 97, true⟩, ⟨4, 10, 3, 100000, true⟩]
    let viewB : List SignedSample := viewA.reverse
    viewsEchoConsistent viewA viewB = true ∧
    sampleMedian viewA = 96 ∧
    sampleMedian viewB = 96 ∧
    sampleDispersionCapped viewA 1 5 = true ∧
    hasEquivocation (viewA ++ viewB) = false := by
  decide

theorem T12_3_digest_merge_iff
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr (d1 ++ d2) =
    (allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d1 &&
     allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d2) := by
  unfold allowEquivQuorumClock
  rw [List.all_append]
  generalize
    (wm.sigValid && hb.quorumValid && allSigsValid viewA && allSigsValid viewB &&
     allSeqBound viewA expectedSeq && allSeqBound viewB expectedSeq &&
     allEpochBound viewA expectedEpoch && allEpochBound viewB expectedEpoch &&
     distinctSampleSigners viewA && distinctSampleSigners viewB &&
     !hasEquivocation (viewA ++ viewB ++ echo) && viewsEchoConsistent viewA viewB &&
     decide (viewA.length ≥ 3 * f + 1) && decide (viewB.length ≥ 3 * f + 1) &&
     skewBounded deltaMax maxSkew &&
     sampleDispersionCapped viewA f maxSkew && sampleDispersionCapped viewB f maxSkew &&
     skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax &&
     skewLeaseFresh (sampleMedian viewB) wm.leaseTtl nowTick deltaMax &&
     skewLeaseFresh (sampleMedian viewA) hb.hbTtl nowTick deltaMax &&
     skewLeaseFresh (sampleMedian viewB) hb.hbTtl nowTick deltaMax &&
     watermarkMonotonic wm minWmSeq && heartbeatMonotonic hb minHbSeq) = pre
  cases pre <;> simp

theorem T12_3_partition_locality
    (nowTick deltaMax maxSkew f expectedSeq expectedEpoch : Nat)
    (viewA viewB echo : List SignedSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) (p : Principal) (k : Epoch)
    (hunrel : ∀ e ∈ d, e.principal ≠ p) :
    let localView' : EpochVec := fun q => if q = p then k else localView q
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView' wm hb minWmSeq minHbSeq clr d =
    allowEquivQuorumClock nowTick deltaMax maxSkew f expectedSeq expectedEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d := by
  intro localView'
  have hall :
      d.all (entryAllowed (effectiveEclipseView localView' wm hb) clr) =
      d.all (entryAllowed (effectiveEclipseView localView wm hb) clr) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h e he
      have hne := hunrel e he
      have hview : effectiveEclipseView localView' wm hb e.principal = effectiveEclipseView localView wm hb e.principal := by
        simp [localView', effectiveEclipseView, effectiveView, joinVec, hne]
      have h' := h e he
      unfold entryAllowed entryFresh at h' ⊢
      rwa [hview] at h'
    · intro h e he
      have hne := hunrel e he
      have hview : effectiveEclipseView localView' wm hb e.principal = effectiveEclipseView localView wm hb e.principal := by
        simp [localView', effectiveEclipseView, effectiveView, joinVec, hne]
      have h' := h e he
      unfold entryAllowed entryFresh at h' ⊢
      rwa [← hview] at h'
  unfold allowEquivQuorumClock
  rw [hall]

end AC.EquivocationQuorumClock
