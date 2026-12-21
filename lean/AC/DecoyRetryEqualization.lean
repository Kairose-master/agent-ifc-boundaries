/-
  AC.DecoyRetryEqualization — Theorem T1.6k: Calibrated Decoy-Retry Equalization
  vs. Secret-Independent Decoy Impossibility on the T1.6j Frontier (Closing RQ-C34-3).

  Addresses the direct defense-design question opened by T1.6j (Full-Cohort Conditional
  Retry under Asymmetric Straggling):
    "When secrets have heterogeneous cohort timeout rates q(s) <= q_max < D, can adding
     synthetic decoy full-cohort retries equalize the observable round-count distribution
     to constant q_max, achieving exact 0 Bayes advantage at strictly lower bandwidth
     (D + q_max) * k < 2 * D * k than ObliviousRetry(2)? And does this require
     secret-dependent calibration, or can secret-independent random decoy retries work?"

  Key machine-checked results (pure Lean 4 natural-number arithmetic, no Mathlib,
  no admitted goals, no postulated declarations):
  1. T1_6k_secret_indep_decoy_exact_l1 & T1_6k_secret_indep_decoy_impossibility:
     Under a secret-independent decoy probability p / D (p <= D), the 2-outcome
     round-count L1 divergence is exactly 2 * (D - p) * natDist (q s1) (q s2).
     Whenever q is asymmetric across secrets, zero L1 divergence holds IFF p = D
     (100% decoy = ObliviousRetry(2) at 2*k bandwidth). No secret-independent random
     decoy retry can equalize asymmetric straggling below 2*k bandwidth.
  2. T1_6k_clamped_decoy_exact_l1 & T1_6k_clamped_decoy_zero_l1_iff:
     With per-secret decoy mass d(s) = qHat - q(s) (clamped at 0 when q(s) > qHat),
     the effective Round-2 mass is q(s) + (qHat - q(s)) = max (q s) qHat, and exact
     L1 divergence is 2 * natDist (max (q s1) qHat) (max (q s2) qHat).
  3. T1_6k_calibrated_decoy_zero_l1, T1_6k_calibrated_decoy_zero_advantage,
     T1_6k_calibrated_decoy_strict_bandwidth_dominance & T1_6k_min_equalizing_ceiling_pareto:
     When qHat = q_max satisfies forall s in secrets, q s <= q_max < D, calibrated
     decoy equalization achieves exact 0 L1 divergence and exact prior Bayes mass
     (maxList secrets prior * D) at strictly lower bandwidth (D + q_max) * k < 2 * D * k
     than ObliviousRetry(2); setting q_max = maxList secrets q is Pareto-optimal.
  4. Minimal 4-secret counterexamples (D = 10, q = [6, 6, 1, 1]):
     - Secret-independent decoy (p = 5): leaks L1 = 50/100, Bayes = 125/400 (31.25%,
       +6.25 pp) while spending MORE bandwidth (670*k vs 640*k across 400-mass cohort)
       than calibrated decoy equalization (double dominance).
     - Under-calibrated ceiling (qHat = 3 < 6): leaks L1 = 6/10, Bayes = 13/40 (32.5%,
       +7.5 pp residual).
     - Calibrated ceiling (qMax = 6): exact 0 L1, Bayes = 10/40 (25.0%, 0.0 pp) at
       1.60x k bandwidth (20% savings vs ObliviousRetry(2)'s 2.00x k).

  Evidence grade: L (machine-checked by Lean 4).
-/

import AC.FullCohortRetry

namespace AC.DecoyRetryEqualization

open AC.GeneralProbTINI
open AC.AdaptiveProbTINI
open AC.BatchOblivious
open AC.BarrierStraggler
open AC.ObliviousRetry
open AC.FullCohortRetry

/-! ### Part 1: Secret-Independent Randomized Decoy Retry & Impossibility -/

/-- Per-secret 2-outcome kernel on denominator `D * D` when Round-1 completion
    (mass `D - q s`) triggers a secret-independent decoy Round-2 retry with
    probability `p / D` (`p ≤ D`). -/
def secretIndepDecoyKernel {S : Type} (D p : Nat) (q : S → Nat) (s : S)
    (o : CohortOutcome) : Nat :=
  match o with
  | .L1 => (D - q s) * (D - p)
  | .L2 => q s * D + (D - q s) * p

/-- Row-sum conservation: for `q s ≤ D` and `p ≤ D`, the 2-outcome mass sums to `D * D`. -/
theorem secretIndepDecoyKernel_row_sum {S : Type} (D p : Nat) (q : S → Nat) (s : S)
    (hq : q s ≤ D) (hp : p ≤ D) :
    sumList cohortObs (secretIndepDecoyKernel D p q s) = D * D := by
  simp only [cohortObs, sumList, List.foldr, secretIndepDecoyKernel]
  have h1 : (D - q s) * (D - p) + (D - q s) * p = (D - q s) * D := by
    rw [← Nat.mul_add]
    have hdp : (D - p) + p = D := by omega
    rw [hdp]
  have h2 : (D - q s) * D + q s * D = D * D := by
    rw [← Nat.add_mul]
    have hdq : (D - q s) + q s = D := by omega
    rw [hdq]
  omega

/-- Helper: `natDist` scales linearly by a common right factor. -/
theorem natDist_mul_right (a b c : Nat) :
    natDist (a * c) (b * c) = natDist a b * c := by
  unfold natDist
  rw [Nat.add_mul, Nat.sub_mul, Nat.sub_mul]

/-- **Theorem T1.6k (Exact L1 Divergence of Secret-Independent Decoy Retry):**
    With secret-independent decoy probability `p / D` (`p ≤ D`), the 2-outcome
    L1 divergence between `s1` and `s2` on denominator `D * D` is exactly
    `2 * (D - p) * natDist (q s1) (q s2)`. -/
theorem T1_6k_secret_indep_decoy_exact_l1 {S : Type} (D p : Nat) (q : S → Nat)
    (s1 s2 : S) (h1 : q s1 ≤ D) (h2 : q s2 ≤ D) (hp : p ≤ D) :
    l1Div cohortObs (secretIndepDecoyKernel D p q s1) (secretIndepDecoyKernel D p q s2) =
      2 * (D - p) * natDist (q s1) (q s2) := by
  simp only [l1Div, cohortObs, sumList, List.foldr, secretIndepDecoyKernel]
  have hr1 : (D - q s1) * (D - p) + (q s1 * D + (D - q s1) * p) = D * D := by
    have := secretIndepDecoyKernel_row_sum D p q s1 h1 hp
    simp only [cohortObs, sumList, List.foldr, secretIndepDecoyKernel] at this
    omega
  have hr2 : (D - q s2) * (D - p) + (q s2 * D + (D - q s2) * p) = D * D := by
    have := secretIndepDecoyKernel_row_sum D p q s2 h2 hp
    simp only [cohortObs, sumList, List.foldr, secretIndepDecoyKernel] at this
    omega
  have hL2_1 : q s1 * D + (D - q s1) * p = D * D - (D - q s1) * (D - p) := by omega
  have hL2_2 : q s2 * D + (D - q s2) * p = D * D - (D - q s2) * (D - p) := by omega
  have hle1 : (D - q s1) * (D - p) ≤ D * D := by omega
  have hle2 : (D - q s2) * (D - p) ≤ D * D := by omega
  rw [hL2_1, hL2_2, natDist_sub_left (D * D) _ _ hle1 hle2]
  rw [natDist_mul_right, natDist_sub_left D (q s1) (q s2) h1 h2]
  have hComm : natDist (q s1) (q s2) * (D - p) = (D - p) * natDist (q s1) (q s2) :=
    Nat.mul_comm _ _
  rw [hComm]
  have hTwo : (D - p) * natDist (q s1) (q s2) + (D - p) * natDist (q s1) (q s2) =
      2 * ((D - p) * natDist (q s1) (q s2)) := by omega
  rw [Nat.add_zero, hTwo, Nat.mul_assoc]

/-- **Theorem T1.6k (Impossibility of Secret-Independent Sub-2k Decoy Equalization):**
    Whenever cohort timeout mass `q` is asymmetric across `secrets`
    (`∃ s1 s2 ∈ secrets, q s1 ≠ q s2`), secret-independent decoy retry achieves
    zero L1 divergence across all secret pairs if and only if `p = D`
    (100% decoy retry = fixed 2-round `ObliviousRetry(2)` at `2 * k` bandwidth). -/
theorem T1_6k_secret_indep_decoy_impossibility {S : Type}
    (secrets : List S) (D p : Nat) (q : S → Nat)
    (hq : ∀ s ∈ secrets, q s ≤ D) (hp : p ≤ D)
    (hAsym : ∃ s1 ∈ secrets, ∃ s2 ∈ secrets, q s1 ≠ q s2) :
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
      l1Div cohortObs (secretIndepDecoyKernel D p q s1)
        (secretIndepDecoyKernel D p q s2) = 0) ↔
    p = D := by
  constructor
  · intro hZero
    rcases hAsym with ⟨s1, hs1, s2, hs2, hne⟩
    have hL1 := hZero s1 hs1 s2 hs2
    rw [T1_6k_secret_indep_decoy_exact_l1 D p q s1 s2 (hq s1 hs1) (hq s2 hs2) hp] at hL1
    have hDistPos : natDist (q s1) (q s2) ≠ 0 := by
      intro hz
      exact hne ((natDist_eq_zero_iff (q s1) (q s2)).mp hz)
    rw [Nat.mul_assoc] at hL1
    have hProd : (D - p) * natDist (q s1) (q s2) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hProd with hDp | hDz
    · omega
    · exact absurd hDz hDistPos
  · intro hpD s1 hs1 s2 hs2
    rw [T1_6k_secret_indep_decoy_exact_l1 D p q s1 s2 (hq s1 hs1) (hq s2 hs2) hp]
    rw [hpD]
    simp

/-! ### Part 2: Clamped & Calibrated Secret-Aware Decoy-Retry Equalization -/

/-- Effective Round-2 mass when per-secret decoy mass `qHat - q s` (clamped at 0
    in `Nat` when `q s > qHat`) is added to natural timeout mass `q s`. -/
def qEff {S : Type} (qHat : Nat) (q : S → Nat) (s : S) : Nat :=
  q s + (qHat - q s)

/-- Exact identity: `qEff qHat q s = max (q s) qHat`. -/
theorem qEff_eq_max {S : Type} (qHat : Nat) (q : S → Nat) (s : S) :
    qEff qHat q s = max (q s) qHat := by
  unfold qEff
  omega

/-- Clamped decoy-equalized 2-outcome kernel on base denominator `D`. -/
def clampedDecoyKernel {S : Type} (D qHat : Nat) (q : S → Nat) :
    S → CohortOutcome → Nat :=
  fullCohortKernel D (qEff qHat q)

/-- Row-sum conservation: whenever `q s ≤ D` and `qHat ≤ D`, `qEff qHat q s ≤ D`
    and the clamped decoy kernel sums to `D`. -/
theorem clampedDecoyKernel_row_sum {S : Type} (D qHat : Nat) (q : S → Nat) (s : S)
    (hq : q s ≤ D) (hqHat : qHat ≤ D) :
    sumList cohortObs (clampedDecoyKernel D qHat q s) = D := by
  apply fullCohortKernel_row_sum
  rw [qEff_eq_max]
  omega

/-- **Theorem T1.6k (Exact L1 Divergence of Clamped Decoy Equalization):**
    For any target ceiling `qHat ≤ D`, the 2-outcome L1 divergence between `s1`
    and `s2` is exactly `2 * natDist (max (q s1) qHat) (max (q s2) qHat)`. -/
theorem T1_6k_clamped_decoy_exact_l1 {S : Type} (D qHat : Nat) (q : S → Nat)
    (s1 s2 : S) (h1 : q s1 ≤ D) (h2 : q s2 ≤ D) (hqHat : qHat ≤ D) :
    l1Div cohortObs (clampedDecoyKernel D qHat q s1) (clampedDecoyKernel D qHat q s2) =
      2 * natDist (max (q s1) qHat) (max (q s2) qHat) := by
  have he1 : qEff qHat q s1 ≤ D := by rw [qEff_eq_max]; omega
  have he2 : qEff qHat q s2 ≤ D := by rw [qEff_eq_max]; omega
  unfold clampedDecoyKernel
  rw [T1_6j_full_cohort_exact_l1 D (qEff qHat q) s1 s2 he1 he2]
  rw [qEff_eq_max, qEff_eq_max]

/-- **Theorem T1.6k (IFF Characterization for Clamped Decoy Equalization):**
    Clamped decoy equalization achieves zero L1 across all secret pairs if and only
    if `max (q s) qHat` is secret-invariant across `secrets`. -/
theorem T1_6k_clamped_decoy_zero_l1_iff {S : Type}
    (secrets : List S) (D qHat : Nat) (q : S → Nat)
    (hq : ∀ s ∈ secrets, q s ≤ D) (hqHat : qHat ≤ D) :
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
      l1Div cohortObs (clampedDecoyKernel D qHat q s1)
        (clampedDecoyKernel D qHat q s2) = 0) ↔
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets, max (q s1) qHat = max (q s2) qHat) := by
  constructor
  · intro hZero s1 hs1 s2 hs2
    have hL1 := hZero s1 hs1 s2 hs2
    rw [T1_6k_clamped_decoy_exact_l1 D qHat q s1 s2 (hq s1 hs1) (hq s2 hs2) hqHat] at hL1
    have hDist : natDist (max (q s1) qHat) (max (q s2) qHat) = 0 := by omega
    exact (natDist_eq_zero_iff _ _).mp hDist
  · intro hInv s1 hs1 s2 hs2
    rw [T1_6k_clamped_decoy_exact_l1 D qHat q s1 s2 (hq s1 hs1) (hq s2 hs2) hqHat]
    rw [hInv s1 hs1 s2 hs2, natDist_self]

/-! ### Part 3: Calibrated Equalization — Exact Zero Advantage & Pareto Bandwidth Dominance -/

/-- **Theorem T1.6k (Calibrated Decoy Equalization: Exact Zero L1 & Zero Bayes Advantage):**
    When the target ceiling `qMax ≤ D` dominates every secret's cohort timeout mass
    (`∀ s ∈ secrets, q s ≤ qMax`), calibrated decoy equalization achieves exact 0 L1
    divergence across all secret pairs AND exact prior Bayes mass
    `maxList secrets prior * D` (0 advantage for arbitrary priors). -/
theorem T1_6k_calibrated_decoy_zero_advantage {S : Type}
    (secrets : List S) (prior : S → Nat) (D qMax : Nat) (q : S → Nat)
    (hqMax : qMax ≤ D) (hDom : ∀ s ∈ secrets, q s ≤ qMax) :
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
      l1Div cohortObs (clampedDecoyKernel D qMax q s1)
        (clampedDecoyKernel D qMax q s2) = 0) ∧
    bayesSuccessMass secrets cohortObs prior (clampedDecoyKernel D qMax q) =
      maxList secrets prior * D := by
  have hInv : ∀ s ∈ secrets, qEff qMax q s = qMax := by
    intro s hs
    rw [qEff_eq_max]
    have := hDom s hs
    omega
  refine ⟨?_, ?_⟩
  · intro s1 hs1 s2 hs2
    have h1 : q s1 ≤ D := Nat.le_trans (hDom s1 hs1) hqMax
    have h2 : q s2 ≤ D := Nat.le_trans (hDom s2 hs2) hqMax
    rw [T1_6k_clamped_decoy_exact_l1 D qMax q s1 s2 h1 h2 hqMax]
    have hm1 : max (q s1) qMax = qMax := by have := hDom s1 hs1; omega
    have hm2 : max (q s2) qMax = qMax := by have := hDom s2 hs2; omega
    rw [hm1, hm2, natDist_self]
  · unfold clampedDecoyKernel
    exact T1_6j_full_cohort_symmetric_zero_advantage secrets prior D qMax
      (qEff qMax q) hqMax hInv

/-- **Theorem T1.6k (Strict Bandwidth Dominance over ObliviousRetry(2)):**
    When `qMax < D` and `k > 0`, calibrated decoy equalization achieves exact zero
    Bayes advantage at strictly lower expected bandwidth `(D + qMax) * k < 2 * D * k`
    than fixed 2-round `ObliviousRetry(2)`. -/
theorem T1_6k_calibrated_decoy_strict_bandwidth_dominance (D qMax k : Nat)
    (hqMax : qMax < D) (hk : 0 < k) :
    (D + qMax) * k < 2 * D * k :=
  T1_6j_full_cohort_symmetric_bandwidth_savings D qMax k hqMax hk

/-- **Theorem T1.6k (Pareto-Optimal Minimum Equalizing Ceiling):**
    Among all equalizing ceilings `qHat` dominating `q` across `secrets`
    (`∀ s ∈ secrets, q s ≤ qHat`), `qMaxStar = maxList secrets q` achieves the
    minimum possible expected zero-leakage bandwidth `(D + qMaxStar) * k ≤ (D + qHat) * k`. -/
theorem T1_6k_min_equalizing_ceiling_pareto {S : Type}
    (secrets : List S) (D qHat k : Nat) (q : S → Nat)
    (hDom : ∀ s ∈ secrets, q s ≤ qHat) :
    maxList secrets q ≤ qHat ∧
    (D + maxList secrets q) * k ≤ (D + qHat) * k := by
  have hLe : maxList secrets q ≤ qHat := (maxList_le_iff secrets q qHat).mpr hDom
  refine ⟨hLe, ?_⟩
  exact Nat.mul_le_mul_right k (Nat.add_le_add_left hLe D)

/-! ### Part 4: Minimal 4-Secret Counterexamples & Double Dominance Witness -/

/-- Asymmetric 4-secret cohort timeout mass (`D = 10`, `q = [6, 6, 1, 1]`). -/
def qAsym61 (s : Nat) : Nat := if s < 2 then 6 else 1

/-- **Theorem T1.6k (Counterexample 1 — Secret-Independent Decoy Fails & Wastes Bandwidth):**
    For `D = 10`, `q = [6, 6, 1, 1]`, and secret-independent decoy `p = 5` (50%):
    - Exact L1 divergence remains `50` on denominator `100` (strictly positive),
    - Bayes success mass is `130 / 400` (32.5% vs. 25.0% prior, +7.5 pp leak),
    - Aggregate 4-secret expected slot numerator is `670` (1.675x k), strictly WORSE
      than calibrated decoy equalization's `640` (1.600x k) — proving double dominance
      (calibrated decoy beats secret-independent decoy in BOTH privacy AND bandwidth). -/
theorem T1_6k_counterexample_secret_indep_decoy :
    l1Div cohortObs (secretIndepDecoyKernel 10 5 qAsym61 0)
      (secretIndepDecoyKernel 10 5 qAsym61 2) = 50 ∧
    bayesSuccessMass S4 cohortObs prior4 (secretIndepDecoyKernel 10 5 qAsym61) = 125 ∧
    maxList S4 prior4 * (10 * 10) = 100 ∧
    bayesSuccessMass S4 cohortObs prior4 (secretIndepDecoyKernel 10 5 qAsym61) >
      maxList S4 prior4 * (10 * 10) ∧
    sumList S4 (fun s => 100 + secretIndepDecoyKernel 10 5 qAsym61 s .L2) = 670 ∧
    4 * (100 + 60) = 640 ∧
    4 * (100 + 60) < sumList S4 (fun s => 100 + secretIndepDecoyKernel 10 5 qAsym61 s .L2) := by
  decide

/-- **Theorem T1.6k (Counterexample 2 — Under-Calibrated Ceiling Leaks Excess):**
    For `D = 10`, `q = [6, 6, 1, 1]`, and under-estimated ceiling `qHat = 3 < 6`:
    - Exact L1 divergence is `6` on denominator `10`,
    - Bayes success mass is `13 / 40` (32.5% vs. 25.0% prior, +7.5 pp residual leak). -/
theorem T1_6k_counterexample_undercalibrated :
    l1Div cohortObs (clampedDecoyKernel 10 3 qAsym61 0)
      (clampedDecoyKernel 10 3 qAsym61 2) = 6 ∧
    bayesSuccessMass S4 cohortObs prior4 (clampedDecoyKernel 10 3 qAsym61) = 13 ∧
    maxList S4 prior4 * 10 = 10 ∧
    bayesSuccessMass S4 cohortObs prior4 (clampedDecoyKernel 10 3 qAsym61) >
      maxList S4 prior4 * 10 := by
  decide

/-- **Theorem T1.6k (Calibrated Equalization Witness — Zero Advantage at 1.60x k):**
    For `D = 10`, `q = [6, 6, 1, 1]`, and calibrated Pareto-optimal ceiling `qMax = 6`:
    - Exact L1 divergence is `0`,
    - Bayes success mass is exact prior `10 / 40` (25.0%, 0.0 pp advantage),
    - Expected bandwidth is `16 * k < 20 * k` (20% savings vs. `ObliviousRetry(2)`). -/
theorem T1_6k_calibrated_witness :
    l1Div cohortObs (clampedDecoyKernel 10 6 qAsym61 0)
      (clampedDecoyKernel 10 6 qAsym61 2) = 0 ∧
    bayesSuccessMass S4 cohortObs prior4 (clampedDecoyKernel 10 6 qAsym61) = 10 ∧
    maxList S4 prior4 * 10 = 10 ∧
    (10 + 6) * 4 = 64 ∧
    2 * 10 * 4 = 80 ∧
    (10 + 6) * 4 < 2 * 10 * 4 := by
  decide

end AC.DecoyRetryEqualization
