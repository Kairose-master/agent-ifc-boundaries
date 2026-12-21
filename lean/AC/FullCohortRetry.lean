/-
  AC.FullCohortRetry — Theorem T1.6j: Full-Cohort Conditional Retry Round-Count
  Timing Channel under Asymmetric Straggling (Closing RQ-C33-2).

  Addresses the natural follow-up to T1.6i (Oblivious Retry vs. Targeted Conditional Retry):
    "What if a conditional retry hides *which* specialist timed out by retrying the
     entire k-specialist cohort whenever any specialist times out (so every round
     emits the identical canonical k-slot batch), leaving only the 1-bit round count
     (1 round vs. 2 rounds) observable?"

  Key machine-checked results (pure Lean 4 natural-number arithmetic, no Mathlib,
  no admitted goals, no postulated declarations):
  1. T1_6j_full_cohort_exact_l1 & T1_6j_full_cohort_zero_l1_iff_invariant:
     Exact L1 divergence between secrets s1, s2 under 2-outcome full-cohort conditional
     retry (L1 = 1 canonical k-slot round, L2 = 2 canonical k-slot rounds) with cohort
     timeout mass q : S → Nat (q s ≤ D) is exactly 2 * natDist (q s1) (q s2), and is
     0 for all secret pairs iff q is secret-invariant (q s1 = q s2).
  2. T1_6j_full_cohort_symmetric_zero_advantage &
     T1_6j_full_cohort_symmetric_bandwidth_savings:
     When cohort timeout mass is secret-invariant (q s = q0 < D), full-cohort
     conditional retry achieves exact 0 Bayes advantage (prior mass maxList * D)
     at strictly lower expected bandwidth (D + q0) * k < 2 * D * k than
     ObliviousRetry(2).
  3. T1_6j_full_cohort_one_bit_ceiling:
     For arbitrary asymmetric q, the 2-outcome round-count observation enforces an exact
     1-bit ceiling: Bayes success mass ≤ 2 * (maxList secrets prior * D)
     (≤ 50.0% for 4 uniform secrets, regardless of how extreme q is).
  4. T1_6j_counterexample_deterministic_asymmetric &
     T1_6j_counterexample_probabilistic_asymmetric:
     Minimal 0-byte-payload, full-slot-hiding 4-secret counterexamples:
     - Deterministic asymmetric (D = 1, q = [1, 1, 0, 0]): L1 = 2, Bayes mass = 2/4
       (50.0% vs. 25.0% prior, +25.0 pp, saturating the 1-bit ceiling).
     - Probabilistic asymmetric (D = 10, q = [9, 9, 1, 1]): L1 = 16, Bayes mass = 18/40
       (45.0% vs. 25.0% prior, +20.0 pp).
  5. T1_6j_oblivious_retry_restores_zero_advantage_asymmetric:
     Fixed 2-round ObliviousRetry(2) restores exact 0 adaptive L1 divergence and exact
     prior Bayes mass (maxList secrets prior * D ^ 2) for arbitrary asymmetric q.

  Evidence grade: L (machine-checked by Lean 4).
-/

import AC.ObliviousRetry

namespace AC.FullCohortRetry

open AC.GeneralProbTINI
open AC.AdaptiveProbTINI
open AC.BatchOblivious
open AC.BarrierStraggler
open AC.ObliviousRetry

/-! ### Part 1: 2-Outcome Full-Cohort Conditional Retry Model -/

/-- Observable round-count outcomes when slot identity is completely hidden:
    - `L1`: 1 canonical k-slot round (no cohort timeout).
    - `L2`: 2 canonical k-slot rounds (cohort timeout triggers full-cohort Round-2 retry). -/
inductive CohortOutcome where
  | L1
  | L2
  deriving DecidableEq, Repr

/-- Canonical duplicate-free observation space for 2-outcome full-cohort retry. -/
def cohortObs : List CohortOutcome := [.L1, .L2]

/-- Per-secret 2-outcome kernel induced by cohort-wide timeout mass `q s ≤ D`. -/
def fullCohortKernel {S : Type} (D : Nat) (q : S → Nat) (s : S) (o : CohortOutcome) : Nat :=
  match o with
  | .L1 => D - q s
  | .L2 => q s

/-- Row-sum conservation: for any `q s ≤ D`, the 2-outcome mass sums to `D`. -/
theorem fullCohortKernel_row_sum {S : Type} (D : Nat) (q : S → Nat) (s : S)
    (hq : q s ≤ D) :
    sumList cohortObs (fullCohortKernel D q s) = D := by
  simp only [cohortObs, sumList, List.foldr, fullCohortKernel]
  omega

/-- Helper: complement distance preserves `natDist`. -/
theorem natDist_sub_left (D a b : Nat) (ha : a ≤ D) (hb : b ≤ D) :
    natDist (D - a) (D - b) = natDist a b := by
  unfold natDist
  omega

/-! ### Part 2: Exact L1 Divergence & Secret-Invariance IFF Characterization -/

/-- **Theorem T1.6j (Exact L1 Divergence of Full-Cohort Conditional Retry):**
    Between any two secrets `s1, s2` with `q s1 ≤ D` and `q s2 ≤ D`, the L1
    divergence of the 2-outcome round-count distribution is exactly
    `2 * natDist (q s1) (q s2)`. -/
theorem T1_6j_full_cohort_exact_l1 {S : Type} (D : Nat) (q : S → Nat)
    (s1 s2 : S) (h1 : q s1 ≤ D) (h2 : q s2 ≤ D) :
    l1Div cohortObs (fullCohortKernel D q s1) (fullCohortKernel D q s2) =
      2 * natDist (q s1) (q s2) := by
  simp only [l1Div, cohortObs, sumList, List.foldr, fullCohortKernel]
  rw [natDist_sub_left D (q s1) (q s2) h1 h2]
  omega

/-- **Theorem T1.6j (Exact IFF Characterization):**
    Full-cohort conditional retry has zero L1 divergence across all secret pairs
    if and only if the cohort-wide timeout mass `q` is secret-invariant. -/
theorem T1_6j_full_cohort_zero_l1_iff_invariant {S : Type}
    (secrets : List S) (D : Nat) (q : S → Nat)
    (hq : ∀ s ∈ secrets, q s ≤ D) :
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
      l1Div cohortObs (fullCohortKernel D q s1) (fullCohortKernel D q s2) = 0) ↔
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets, q s1 = q s2) := by
  constructor
  · intro hZero s1 hs1 s2 hs2
    have hL1 := hZero s1 hs1 s2 hs2
    rw [T1_6j_full_cohort_exact_l1 D q s1 s2 (hq s1 hs1) (hq s2 hs2)] at hL1
    have hDist : natDist (q s1) (q s2) = 0 := by omega
    exact (natDist_eq_zero_iff (q s1) (q s2)).mp hDist
  · intro hInv s1 hs1 s2 hs2
    rw [T1_6j_full_cohort_exact_l1 D q s1 s2 (hq s1 hs1) (hq s2 hs2)]
    rw [hInv s1 hs1 s2 hs2, natDist_self]

/-! ### Part 3: Symmetric Regime — Exact Zero Advantage & Strict Bandwidth Savings -/

/-- Helper: `maxList` respects pointwise equality on the list. -/
theorem maxList_congr {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : maxList xs f = maxList xs g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [maxList, List.foldr]
    have ha : f a = g a := h a (List.mem_cons_self ..)
    have hrest : maxList rest f = maxList rest g :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [maxList] at hrest
    rw [ha, hrest]

/-- **Theorem T1.6j (Symmetric Full-Cohort Zero Bayes Advantage):**
    When cohort timeout mass is secret-invariant (`q s = q0 ≤ D` for all `s ∈ secrets`),
    full-cohort conditional retry achieves exact zero Bayes attacker advantage:
    Bayes success mass equals exact prior mass `maxList secrets prior * D`. -/
theorem T1_6j_full_cohort_symmetric_zero_advantage {S : Type}
    (secrets : List S) (prior : S → Nat) (D q0 : Nat) (q : S → Nat)
    (hq0 : q0 ≤ D) (hInv : ∀ s ∈ secrets, q s = q0) :
    bayesSuccessMass secrets cohortObs prior (fullCohortKernel D q) =
      maxList secrets prior * D := by
  simp only [bayesSuccessMass, cohortObs, sumList, List.foldr, fullCohortKernel]
  have h1 :
      maxList secrets (fun s => prior s * (D - q s)) =
      maxList secrets (fun s => prior s * (D - q0)) :=
    maxList_congr secrets (fun s hs => by rw [hInv s hs])
  have h2 :
      maxList secrets (fun s => prior s * q s) =
      maxList secrets (fun s => prior s * q0) :=
    maxList_congr secrets (fun s hs => by rw [hInv s hs])
  rw [h1, h2, maxList_mul_right, maxList_mul_right]
  have hDist :
      maxList secrets prior * (D - q0) + maxList secrets prior * q0 =
      maxList secrets prior * ((D - q0) + q0) := by
    rw [Nat.mul_add]
  have hSum : (D - q0) + q0 = D := by omega
  rw [hSum] at hDist
  omega

/-- Expected slot-bandwidth identity (scaled by denominator `D`):
    `(D - q0) * k + q0 * (2 * k) = (D + q0) * k`. -/
theorem full_cohort_expected_bandwidth_eq (D q0 k : Nat) (hq0 : q0 ≤ D) :
    (D - q0) * k + q0 * (2 * k) = (D + q0) * k := by
  have h1 : q0 * (2 * k) = (2 * q0) * k := by
    rw [← Nat.mul_assoc, Nat.mul_comm q0 2]
  rw [h1, ← Nat.add_mul]
  have h2 : (D - q0) + 2 * q0 = D + q0 := by omega
  rw [h2]

/-- **Theorem T1.6j (Symmetric Strict Bandwidth Savings over ObliviousRetry(2)):**
    When `q0 < D` and `k > 0`, symmetric full-cohort conditional retry uses strictly
    less expected slot bandwidth `(D + q0) * k` than fixed 2-round `ObliviousRetry(2)`
    (`2 * D * k`), while preserving exact 0 Bayes advantage. -/
theorem T1_6j_full_cohort_symmetric_bandwidth_savings (D q0 k : Nat)
    (hq0 : q0 < D) (hk : 0 < k) :
    (D + q0) * k < 2 * D * k := by
  have hStep : D + q0 < 2 * D := by omega
  exact Nat.mul_lt_mul_of_pos_right hStep hk

/-! ### Part 4: Exact 1-Bit Ceiling for Arbitrary Asymmetric Timeout Mass -/

/-- **Theorem T1.6j (1-Bit Ceiling under Arbitrary Asymmetric Straggling):**
    Because slot identity is completely hidden and only the binary round count
    (`L1` vs `L2`) is observable, for *any* secret-dependent cohort timeout mass `q`
    bounded by `D`, the Bayes attacker success mass is bounded above by
    `2 * (maxList secrets prior * D)` (at most 2x the prior — i.e., <= 50.0% for
    4 uniform secrets). -/
theorem T1_6j_full_cohort_one_bit_ceiling {S : Type}
    (secrets : List S) (prior : S → Nat) (D : Nat) (q : S → Nat)
    (hq : ∀ s ∈ secrets, q s ≤ D) :
    bayesSuccessMass secrets cohortObs prior (fullCohortKernel D q) ≤
      2 * (maxList secrets prior * D) := by
  simp only [bayesSuccessMass, cohortObs, sumList, List.foldr, fullCohortKernel]
  have hL1 : maxList secrets (fun s => prior s * (D - q s)) ≤ maxList secrets prior * D := by
    rw [maxList_le_iff]
    intro s hs
    have hp : prior s ≤ maxList secrets prior := le_maxList secrets prior hs
    have hd : D - q s ≤ D := Nat.sub_le D (q s)
    exact Nat.mul_le_mul hp hd
  have hL2 : maxList secrets (fun s => prior s * q s) ≤ maxList secrets prior * D := by
    rw [maxList_le_iff]
    intro s hs
    have hp : prior s ≤ maxList secrets prior := le_maxList secrets prior hs
    have hqs : q s ≤ D := hq s hs
    exact Nat.mul_le_mul hp hqs
  omega

/-! ### Part 5: Minimal 4-Secret Counterexamples (0-Byte Payload, Full Slot Hiding) -/

/-- Deterministic asymmetric cohort timeout mass (`D = 1`, `q = [1, 1, 0, 0]`). -/
def qDetAsym (s : Nat) : Nat := if s < 2 then 1 else 0

/-- Probabilistic asymmetric cohort timeout mass (`D = 10`, `q = [9, 9, 1, 1]`). -/
def qProbAsym (s : Nat) : Nat := if s < 2 then 9 else 1

/-- **Theorem T1.6j (Deterministic Asymmetric Counterexample):**
    With 4 uniform secrets, 0-byte payload, full slot hiding, `D = 1`, and
    `q = [1, 1, 0, 0]`, L1 divergence is 2 and Bayes success mass jumps from prior
    1/4 (25.0%) to 2/4 (50.0%, +25.0 pp), exactly saturating the 1-bit ceiling. -/
theorem T1_6j_counterexample_deterministic_asymmetric :
    l1Div cohortObs (fullCohortKernel 1 qDetAsym 0) (fullCohortKernel 1 qDetAsym 2) = 2 ∧
    bayesSuccessMass S4 cohortObs prior4 (fullCohortKernel 1 qDetAsym) = 2 ∧
    maxList S4 prior4 * 1 = 1 ∧
    bayesSuccessMass S4 cohortObs prior4 (fullCohortKernel 1 qDetAsym) =
      2 * (maxList S4 prior4 * 1) ∧
    bayesSuccessMass S4 cohortObs prior4 (fullCohortKernel 1 qDetAsym) >
      maxList S4 prior4 * 1 := by
  decide

/-- **Theorem T1.6j (Probabilistic Asymmetric Counterexample):**
    With 4 uniform secrets, 0-byte payload, full slot hiding, `D = 10`, and
    `q = [9, 9, 1, 1]`, L1 divergence is 16 and Bayes success mass jumps from prior
    10/40 (25.0%) to 18/40 (45.0%, +20.0 pp). -/
theorem T1_6j_counterexample_probabilistic_asymmetric :
    l1Div cohortObs (fullCohortKernel 10 qProbAsym 0) (fullCohortKernel 10 qProbAsym 2) = 16 ∧
    bayesSuccessMass S4 cohortObs prior4 (fullCohortKernel 10 qProbAsym) = 18 ∧
    maxList S4 prior4 * 10 = 10 ∧
    bayesSuccessMass S4 cohortObs prior4 (fullCohortKernel 10 qProbAsym) >
      maxList S4 prior4 * 10 := by
  decide

/-! ### Part 6: ObliviousRetry(2) Restores Exact Zero Advantage under Asymmetric Straggling -/

/-- Lift a cohort-timeout kernel `fullCohortKernel D q` into a raw straggler arrival
    kernel for `dummySubstitutePushforward`. -/
def cohortRawKernel {S B : Type} (D : Nat) (q : S → Nat) :
    S → Nat → List B → CohortOutcome → Nat :=
  fun s _ _ o => fullCohortKernel D q s o

/-- **Theorem T1.6j (ObliviousRetry(2) Restores Zero Advantage under Asymmetric q):**
    Running fixed 2-round `ObliviousRetry(2)` (pushforward of the arbitrary asymmetric
    cohort-timeout raw kernel onto a canonical k-slot observation `bCanon`) restores
    exact 0 adaptive L1 divergence across all secret pairs AND exact prior Bayes mass
    `maxList secrets prior * D ^ 2` (0 advantage). -/
theorem T1_6j_oblivious_retry_restores_zero_advantage_asymmetric
    {S Sp B : Type} [DecidableEq Sp] [DecidableEq B]
    (secrets : List S) (roster : List Sp) (obs : List B)
    (prior : S → Nat) (D : Nat) (q : S → Nat) (bCanon : B)
    (hNodup : obs.Nodup) (hMem : bCanon ∈ obs)
    (hq : ∀ s ∈ secrets, q s ≤ D) :
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
      adaptiveTraceL1 obs
        (dummySubstitutePushforward cohortObs (cohortRawKernel (B := B) D q) bCanon s1)
        (dummySubstitutePushforward cohortObs (cohortRawKernel (B := B) D q) bCanon s2) 2 0 [] = 0) ∧
    adaptiveBayesSuccessMass secrets obs prior
      (dummySubstitutePushforward cohortObs (cohortRawKernel (B := B) D q) bCanon) 2 0 [] =
      maxList secrets prior * D ^ 2 := by
  have hL : ∀ s ∈ secrets, ∀ (t' : Nat) (h' : List B),
      sumList cohortObs (fun o => cohortRawKernel (B := B) D q s t' h' o) = D := by
    intro s hs _ _
    exact fullCohortKernel_row_sum D q s (hq s hs)
  refine ⟨?_, ?_⟩
  · intro s1 hs1 s2 hs2
    exact T1_6i_oblivious_retry_zero_l1 secrets obs cohortObs (cohortRawKernel (B := B) D q)
      bCanon D hL s1 s2 hs1 hs2 2 0 []
  · exact T1_6i_oblivious_retry_zero_advantage secrets roster cohortObs obs prior
      (cohortRawKernel (B := B) D q) bCanon D 2 0 [] hNodup hMem hL

end AC.FullCohortRetry
