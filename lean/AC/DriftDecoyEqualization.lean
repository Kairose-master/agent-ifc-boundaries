/-
  AC.DriftDecoyEqualization — Theorem T1.6l: Non-Stationary Drift, Stale-Calibration
  Amplification, Safety-Margin Attenuation, and Online Recalibration under Decoy-Retry
  Equalization (Closing RQ-C35-1).

  Addresses the direct non-stationarity question opened by T1.6k (Calibrated
  Decoy-Retry Equalization):
    "T1.6k assumes known stationary cohort timeout rates q(s) <= q_max. When real LLM
     serving latency drifts so true rates qTrue(s) deviate from stale estimates qHat(s),
     does a secret-independent uniform load spike break equalization? Can a conservative
     safety-margin buffer qBuf = q_max + delta < D restore exact zero leakage, or when
     does zero leakage survive drift?"

  Key machine-checked results (pure Lean 4 natural-number arithmetic, no Mathlib,
  no admitted goals, no postulated declarations):
  1. T1_6l_stale_decoy_exact_l1 & T1_6l_zero_l1_iff:
     With stale estimate qHat(s) <= qBuf <= D, survival mass u(s) = D - qHat(s) > 0,
     common survival multiple U = c(s) * u(s), and true timeout mass qTrue(s) <= D,
     the 2-outcome L1 divergence on denominator D * U is exactly
       2 * (D - qBuf) * natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2).
     Zero L1 holds IFF either qBuf = D (ObliviousRetry(2)) OR survival-rate drift is
     proportional across secrets: (D - qTrue s1) * u(s2) = (D - qTrue s2) * u(s1).
  2. T1_6l_uniform_additive_drift_exact_l1 & T1_6l_uniform_drift_impossibility:
     Under a completely secret-independent uniform additive load spike Delta > 0
     (qTrue s = qHat s + Delta <= D), L1 divergence on denominator D * u1 * u2 is
       2 * (D - qBuf) * Delta * natDist (qHat s1) (qHat s2).
     Whenever qHat is heterogeneous and Delta > 0, NO finite safety-margin buffer
     qBuf < D can eliminate leakage: zero L1 holds IFF qBuf = D (2*k bandwidth).
  3. T1_6l_proportional_survival_invariance & T1_6l_proportional_survival_zero_advantage:
     When drift scales survival rates proportionally across all secrets, stale decoy
     equalization retains exact 0 L1 divergence and exact prior Bayes mass for EVERY
     qBuf <= D without re-calibration.
  4. T1_6l_safety_margin_linear_attenuation:
     Raising the ceiling from qMax to qBuf = qMax + delta <= D scales L1 divergence
     by the exact linear factor (D - qBuf) / (D - qMax):
       (D - qMax) * L1(qBuf) = (D - qBuf) * L1(qMax).
  5. T1_6l_online_recalibration_error_bound & T1_6l_recalibrated_zero_advantage:
     If an online estimator bounds |qTrue s - qHat s| <= eps, then L1 divergence on
     denominator D * U is bounded by 2 * (D - qBuf) * eps * (c s1 + c s2); when
     recalibration drives eps = 0 and qBuf >= qTrue s, exact 0 L1 and prior Bayes
     mass are restored at strictly lower bandwidth than ObliviousRetry(2).
  6. Minimal 4-secret counterexamples & double-dominance witness (D = 10, qHat = [6,6,1,1],
     uniform additive drift Delta = +3 => qTrue = [9,9,4,4], U = 36, D*U = 360):
     - StaleCalibrated (qBuf = 6): L1 = 120/360, Bayes = 420/1440 (29.17%, +4.17 pp).
     - SafetyMargin-80 (qBuf = 8): L1 = 60/360 (exact 0.5x attenuation), Bayes =
       390/1440 (27.08%, +2.08 pp residual leak) at 2748/1440 (1.908x k) bandwidth.
     - OnlineRecalibrated (qHat' = qTrue, qBuf = 9): L1 = 0, Bayes = 360/1440 (25.0%)
       at 2736/1440 (1.900x k) bandwidth — double-dominating SafetyMargin-80 in BOTH
       privacy (0 < 60) and bandwidth (2736 < 2748 < 2880).
     - ProportionalDrift (D = 20, qHat = [12,12,2,2], survival scale 1/2 => qTrue =
       [16,16,11,11], qBuf = 12): exact 0 L1 and prior Bayes mass at 1.80x k bandwidth.

  Evidence grade: L (machine-checked by Lean 4).
-/

import AC.DecoyRetryEqualization

namespace AC.DriftDecoyEqualization

open AC.GeneralProbTINI
open AC.AdaptiveProbTINI
open AC.BatchOblivious
open AC.BarrierStraggler
open AC.ObliviousRetry
open AC.FullCohortRetry
open AC.DecoyRetryEqualization

/-! ### Part 1: Stale-Calibrated Decoy Kernel on Common Denominator `D * U` -/

/-- Per-secret 2-outcome kernel on common denominator `D * U` when the scheduler
    uses stale estimate `qHat` and buffered ceiling `qBuf` (`qHat s <= qBuf <= D`)
    with cofactor `c s` satisfying `c s * (D - qHat s) = U`, while the true Round-1
    timeout mass is `qTrue s <= D`.
    The Round-1 stay probability is `((D - qTrue s) / D) * ((D - qBuf) / (D - qHat s))`
    = `((D - qTrue s) * (D - qBuf) * c s) / (D * U)`. -/
def staleDecoyKernel {S : Type} (D U qBuf : Nat) (c qTrue : S → Nat) (s : S)
    (o : CohortOutcome) : Nat :=
  match o with
  | .L1 => (D - qTrue s) * (D - qBuf) * c s
  | .L2 => D * U - (D - qTrue s) * (D - qBuf) * c s

/-- Auxiliary bound: `(D - qTrue s) * (D - qBuf) * c s <= D * U` whenever
    `qHat s <= qBuf <= D` and `c s * (D - qHat s) = U`. -/
theorem staleDecoy_L1_le_DU {S : Type} (D U qBuf : Nat) (c qHat qTrue : S → Nat) (s : S)
    (hBuf : qHat s ≤ qBuf) (hU : c s * (D - qHat s) = U) :
    (D - qTrue s) * (D - qBuf) * c s ≤ D * U := by
  have h1 : D - qTrue s ≤ D := Nat.sub_le D (qTrue s)
  have h2 : D - qBuf ≤ D - qHat s := Nat.sub_le_sub_left hBuf D
  have h3 : (D - qTrue s) * (D - qBuf) ≤ D * (D - qHat s) := Nat.mul_le_mul h1 h2
  have h4 : (D - qTrue s) * (D - qBuf) * c s ≤ D * (D - qHat s) * c s :=
    Nat.mul_le_mul_right (c s) h3
  have h5 : D * (D - qHat s) * c s = D * U := by
    rw [Nat.mul_assoc, Nat.mul_comm (D - qHat s) (c s), hU]
  omega

/-- Row-sum conservation: for `qHat s <= qBuf <= D` and `c s * (D - qHat s) = U`,
    the 2-outcome mass sums to `D * U`. -/
theorem staleDecoyKernel_row_sum {S : Type} (D U qBuf : Nat) (c qHat qTrue : S → Nat) (s : S)
    (hBuf : qHat s ≤ qBuf) (hU : c s * (D - qHat s) = U) :
    sumList cohortObs (staleDecoyKernel D U qBuf c qTrue s) = D * U := by
  simp only [cohortObs, sumList, List.foldr, staleDecoyKernel]
  have hle := staleDecoy_L1_le_DU D U qBuf c qHat qTrue s hBuf hU
  omega

/-- Helper: `natDist` scales linearly by a common left factor. -/
theorem natDist_mul_left (c a b : Nat) :
    natDist (c * a) (c * b) = c * natDist a b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b, DecoyRetryEqualization.natDist_mul_right, Nat.mul_comm]

/-- Helper: triangle inequality for `natDist`. -/
theorem natDist_triangle (a b c : Nat) :
    natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist
  omega

/-- **Theorem T1.6l (Exact L1 Divergence under Stale Calibration & Non-Stationary Drift):**
    On common denominator `D * U`, the 2-outcome L1 divergence between `s1` and `s2`
    is exactly `2 * (D - qBuf) * natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2)`. -/
theorem T1_6l_stale_decoy_exact_l1 {S : Type} (D U qBuf : Nat) (c qHat qTrue : S → Nat)
    (s1 s2 : S)
    (hBuf1 : qHat s1 ≤ qBuf) (hBuf2 : qHat s2 ≤ qBuf)
    (hU1 : c s1 * (D - qHat s1) = U) (hU2 : c s2 * (D - qHat s2) = U) :
    l1Div cohortObs (staleDecoyKernel D U qBuf c qTrue s1)
      (staleDecoyKernel D U qBuf c qTrue s2) =
      2 * (D - qBuf) * natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2) := by
  simp only [l1Div, cohortObs, sumList, List.foldr, staleDecoyKernel]
  have hle1 := staleDecoy_L1_le_DU D U qBuf c qHat qTrue s1 hBuf1 hU1
  have hle2 := staleDecoy_L1_le_DU D U qBuf c qHat qTrue s2 hBuf2 hU2
  rw [natDist_sub_left (D * U) _ _ hle1 hle2]
  have hSwap1 : (D - qTrue s1) * (D - qBuf) * c s1 = (D - qBuf) * ((D - qTrue s1) * c s1) := by
    ac_rfl
  have hSwap2 : (D - qTrue s2) * (D - qBuf) * c s2 = (D - qBuf) * ((D - qTrue s2) * c s2) := by
    ac_rfl
  rw [hSwap1, hSwap2, natDist_mul_left, Nat.add_zero]
  have hTwo : (D - qBuf) * natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2) +
      (D - qBuf) * natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2) =
      2 * ((D - qBuf) * natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2)) := by omega
  rw [hTwo, Nat.mul_assoc]

/-- **Theorem T1.6l (Exact Zero-L1 IFF Characterization under Drift):**
    For `qBuf <= D`, stale decoy equalization achieves zero L1 divergence between
    `s1` and `s2` if and only if either `qBuf = D` (`ObliviousRetry(2)`) or
    `(D - qTrue s1) * c s1 = (D - qTrue s2) * c s2` (proportional survival drift). -/
theorem T1_6l_zero_l1_iff {S : Type} (D U qBuf : Nat) (c qHat qTrue : S → Nat)
    (s1 s2 : S)
    (hqBuf : qBuf ≤ D)
    (hBuf1 : qHat s1 ≤ qBuf) (hBuf2 : qHat s2 ≤ qBuf)
    (hU1 : c s1 * (D - qHat s1) = U) (hU2 : c s2 * (D - qHat s2) = U) :
    l1Div cohortObs (staleDecoyKernel D U qBuf c qTrue s1)
      (staleDecoyKernel D U qBuf c qTrue s2) = 0 ↔
    qBuf = D ∨ (D - qTrue s1) * c s1 = (D - qTrue s2) * c s2 := by
  rw [T1_6l_stale_decoy_exact_l1 D U qBuf c qHat qTrue s1 s2 hBuf1 hBuf2 hU1 hU2]
  constructor
  · intro hZero
    rw [Nat.mul_assoc] at hZero
    have hProd : (D - qBuf) * natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2) = 0 := by
      omega
    rcases Nat.mul_eq_zero.mp hProd with hB | hD
    · left; omega
    · right; exact (natDist_eq_zero_iff _ _).mp hD
  · intro hOr
    rcases hOr with hB | hEq
    · rw [hB]; simp
    · rw [hEq, natDist_self]; simp

/-! ### Part 2: Uniform Additive Load Spike Breaks Calibrated Equalization -/

/-- Pairwise survival-product denominator `(D - qHat s1) * (D - qHat s2)` cofactor
    for `s1` is `D - qHat s2` and for `s2` is `D - qHat s1`. -/
theorem uniform_additive_drift_term (D q1 q2 delta : Nat)
    (h1 : q1 + delta ≤ D) (h2 : q2 + delta ≤ D) :
    natDist ((D - (q1 + delta)) * (D - q2)) ((D - (q2 + delta)) * (D - q1)) =
      delta * natDist q1 q2 := by
  have ha : (D - (q1 + delta)) * (D - q2) + delta * (D - q2) = (D - q1) * (D - q2) := by
    rw [← Nat.add_mul]
    have : D - (q1 + delta) + delta = D - q1 := by omega
    rw [this]
  have hb : (D - (q2 + delta)) * (D - q1) + delta * (D - q1) = (D - q1) * (D - q2) := by
    rw [← Nat.add_mul]
    have : D - (q2 + delta) + delta = D - q2 := by omega
    rw [this, Nat.mul_comm]
  have hle1 : delta * (D - q2) ≤ (D - q1) * (D - q2) := by omega
  have hle2 : delta * (D - q1) ≤ (D - q1) * (D - q2) := by omega
  have hSub1 : (D - (q1 + delta)) * (D - q2) = (D - q1) * (D - q2) - delta * (D - q2) := by omega
  have hSub2 : (D - (q2 + delta)) * (D - q1) = (D - q1) * (D - q2) - delta * (D - q1) := by omega
  rw [hSub1, hSub2, natDist_sub_left ((D - q1) * (D - q2)) _ _ hle1 hle2]
  rw [natDist_mul_left, natDist_sub_left D q2 q1 (by omega) (by omega), natDist_comm]

/-- **Theorem T1.6l (Exact L1 Divergence under Uniform Additive Load Spike):**
    When a secret-independent uniform additive load spike `delta` shifts every
    secret's timeout rate to `qTrue s = qHat s + delta <= D`, on the pairwise
    denominator `D * (D - qHat s1) * (D - qHat s2)` (with `c s1 = D - qHat s2`
    and `c s2 = D - qHat s1`), the L1 divergence is exactly
    `2 * (D - qBuf) * delta * natDist (qHat s1) (qHat s2)`. -/
theorem T1_6l_uniform_additive_drift_exact_l1 {S : Type} (D qBuf delta : Nat)
    (qHat : S → Nat) (s1 s2 : S)
    (hBuf1 : qHat s1 ≤ qBuf) (hBuf2 : qHat s2 ≤ qBuf)
    (hd1 : qHat s1 + delta ≤ D) (hd2 : qHat s2 + delta ≤ D)
    (c : S → Nat) (hc1 : c s1 = D - qHat s2) (hc2 : c s2 = D - qHat s1) :
    l1Div cohortObs
      (staleDecoyKernel D ((D - qHat s1) * (D - qHat s2)) qBuf c (fun s => qHat s + delta) s1)
      (staleDecoyKernel D ((D - qHat s1) * (D - qHat s2)) qBuf c (fun s => qHat s + delta) s2) =
      2 * (D - qBuf) * (delta * natDist (qHat s1) (qHat s2)) := by
  have hU1 : c s1 * (D - qHat s1) = (D - qHat s1) * (D - qHat s2) := by
    rw [hc1, Nat.mul_comm]
  have hU2 : c s2 * (D - qHat s2) = (D - qHat s1) * (D - qHat s2) := by
    rw [hc2]
  rw [T1_6l_stale_decoy_exact_l1 D ((D - qHat s1) * (D - qHat s2)) qBuf c qHat
        (fun s => qHat s + delta) s1 s2 hBuf1 hBuf2 hU1 hU2]
  rw [hc1, hc2, uniform_additive_drift_term D (qHat s1) (qHat s2) delta hd1 hd2]

/-- **Theorem T1.6l (Impossibility of Finite Safety-Margin Elimination under Uniform Drift):**
    Under heterogeneous baseline `qHat s1 ≠ qHat s2` and any positive uniform additive
    load spike `delta > 0`, NO safety-margin ceiling `qBuf < D` eliminates leakage:
    L1 divergence is zero if and only if `qBuf = D` (`ObliviousRetry(2)` at `2 * k` bandwidth). -/
theorem T1_6l_uniform_drift_impossibility {S : Type} (D qBuf delta : Nat)
    (qHat : S → Nat) (s1 s2 : S)
    (hqBuf : qBuf ≤ D)
    (hBuf1 : qHat s1 ≤ qBuf) (hBuf2 : qHat s2 ≤ qBuf)
    (hd1 : qHat s1 + delta ≤ D) (hd2 : qHat s2 + delta ≤ D)
    (hDeltaPos : 0 < delta) (hHet : qHat s1 ≠ qHat s2)
    (c : S → Nat) (hc1 : c s1 = D - qHat s2) (hc2 : c s2 = D - qHat s1) :
    l1Div cohortObs
      (staleDecoyKernel D ((D - qHat s1) * (D - qHat s2)) qBuf c (fun s => qHat s + delta) s1)
      (staleDecoyKernel D ((D - qHat s1) * (D - qHat s2)) qBuf c (fun s => qHat s + delta) s2) = 0 ↔
    qBuf = D := by
  rw [T1_6l_uniform_additive_drift_exact_l1 D qBuf delta qHat s1 s2 hBuf1 hBuf2 hd1 hd2 c hc1 hc2]
  constructor
  · intro hZero
    have hDistPos : natDist (qHat s1) (qHat s2) ≠ 0 := by
      intro hz
      exact hHet ((natDist_eq_zero_iff _ _).mp hz)
    rw [Nat.mul_assoc] at hZero
    have hProd : (D - qBuf) * (delta * natDist (qHat s1) (qHat s2)) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hProd with hB | hR
    · omega
    · rcases Nat.mul_eq_zero.mp hR with hD0 | hDist0
      · omega
      · exact absurd hDist0 hDistPos
  · intro hEq
    rw [hEq]; simp

/-! ### Part 3: Safety-Margin Linear Attenuation & Proportional Survival Invariance -/

/-- **Theorem T1.6l (Exact Linear Attenuation of Safety-Margin Buffering):**
    Raising the target ceiling from `qMax` to `qBuf` (`qHat s <= qMax <= qBuf <= D`)
    scales L1 divergence by the exact ratio `(D - qBuf) / (D - qMax)`:
    `(D - qMax) * L1(qBuf) = (D - qBuf) * L1(qMax)`. -/
theorem T1_6l_safety_margin_linear_attenuation {S : Type} (D U qMax qBuf : Nat)
    (c qHat qTrue : S → Nat) (s1 s2 : S)
    (hMax1 : qHat s1 ≤ qMax) (hMax2 : qHat s2 ≤ qMax)
    (hBuf1 : qHat s1 ≤ qBuf) (hBuf2 : qHat s2 ≤ qBuf)
    (hU1 : c s1 * (D - qHat s1) = U) (hU2 : c s2 * (D - qHat s2) = U) :
    (D - qMax) * l1Div cohortObs (staleDecoyKernel D U qBuf c qTrue s1)
      (staleDecoyKernel D U qBuf c qTrue s2) =
    (D - qBuf) * l1Div cohortObs (staleDecoyKernel D U qMax c qTrue s1)
      (staleDecoyKernel D U qMax c qTrue s2) := by
  rw [T1_6l_stale_decoy_exact_l1 D U qBuf c qHat qTrue s1 s2 hBuf1 hBuf2 hU1 hU2]
  rw [T1_6l_stale_decoy_exact_l1 D U qMax c qHat qTrue s1 s2 hMax1 hMax2 hU1 hU2]
  ac_rfl

/-- **Theorem T1.6l (Proportional Survival Drift Invariance — Zero L1 & Zero Advantage):**
    Whenever drift preserves the weighted survival product `(D - qTrue s) * c s = K`
    across all `s ∈ secrets`, stale decoy equalization retains exact 0 L1 divergence
    AND exact prior Bayes mass `maxList secrets prior * (D * U)` for any `qBuf <= D`. -/
theorem T1_6l_proportional_survival_zero_advantage {S : Type}
    (secrets : List S) (prior : S → Nat) (D U qBuf K : Nat) (c qHat qTrue : S → Nat)
    (hBuf : ∀ s ∈ secrets, qHat s ≤ qBuf)
    (hU : ∀ s ∈ secrets, c s * (D - qHat s) = U)
    (hProp : ∀ s ∈ secrets, (D - qTrue s) * c s = K) :
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
      l1Div cohortObs (staleDecoyKernel D U qBuf c qTrue s1)
        (staleDecoyKernel D U qBuf c qTrue s2) = 0) ∧
    bayesSuccessMass secrets cohortObs prior (staleDecoyKernel D U qBuf c qTrue) =
      maxList secrets prior * (D * U) := by
  have hKernelEq : ∀ s ∈ secrets, ∀ o : CohortOutcome,
      staleDecoyKernel D U qBuf c qTrue s o =
        match o with
        | .L1 => K * (D - qBuf)
        | .L2 => D * U - K * (D - qBuf) := by
    intro s hs o
    have hL1 : (D - qTrue s) * (D - qBuf) * c s = K * (D - qBuf) := by
      have hp := hProp s hs
      have : (D - qTrue s) * (D - qBuf) * c s = (D - qTrue s) * c s * (D - qBuf) := by ac_rfl
      rw [this, hp]
    cases o with
    | L1 => simp only [staleDecoyKernel, hL1]
    | L2 => simp only [staleDecoyKernel, hL1]
  refine ⟨?_, ?_⟩
  · intro s1 hs1 s2 hs2
    rw [T1_6l_stale_decoy_exact_l1 D U qBuf c qHat qTrue s1 s2
          (hBuf s1 hs1) (hBuf s2 hs2) (hU s1 hs1) (hU s2 hs2)]
    rw [hProp s1 hs1, hProp s2 hs2, natDist_self]; simp
  · have hRowConst : ∀ s ∈ secrets,
        sumList cohortObs (staleDecoyKernel D U qBuf c qTrue s) = D * U :=
      fun s hs => staleDecoyKernel_row_sum D U qBuf c qHat qTrue s (hBuf s hs) (hU s hs)
    have hConstObs : ∀ o ∈ cohortObs, ∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
        staleDecoyKernel D U qBuf c qTrue s1 o = staleDecoyKernel D U qBuf c qTrue s2 o := by
      intro o _ s1 hs1 s2 hs2
      rw [hKernelEq s1 hs1 o, hKernelEq s2 hs2 o]
    -- Use secret-independent kernel Bayes mass identity directly on cohortObs
    cases secrets with
    | nil =>
      simp [bayesSuccessMass, maxList, sumList, cohortObs]
    | cons s0 rest =>
      have hs0 : s0 ∈ s0 :: rest := List.mem_cons_self
      have hK_le : K * (D - qBuf) ≤ D * U := by
        have := staleDecoy_L1_le_DU D U qBuf c qHat qTrue s0 (hBuf s0 hs0) (hU s0 hs0)
        have hp := hProp s0 hs0
        have hSwap : (D - qTrue s0) * (D - qBuf) * c s0 = K * (D - qBuf) := by
          have : (D - qTrue s0) * (D - qBuf) * c s0 = (D - qTrue s0) * c s0 * (D - qBuf) := by ac_rfl
          rw [this, hp]
        omega
      have hMax : ∀ (o : CohortOutcome),
          maxList (s0 :: rest) (fun s => prior s * staleDecoyKernel D U qBuf c qTrue s o) =
            maxList (s0 :: rest) prior * staleDecoyKernel D U qBuf c qTrue s0 o := by
        intro o
        have hEqOn : ∀ s ∈ s0 :: rest,
            prior s * staleDecoyKernel D U qBuf c qTrue s o =
              prior s * staleDecoyKernel D U qBuf c qTrue s0 o := by
          intro s hs
          rw [hKernelEq s hs o, hKernelEq s0 hs0 o]
        -- prove by induction over list
        have hCongr : ∀ (L : List S) (f g : S → Nat), (∀ x ∈ L, f x = g x) →
            maxList L f = maxList L g := by
          intro L f g hfg
          induction L with
          | nil => rfl
          | cons x xs ih =>
            simp only [maxList, List.foldr]
            rw [hfg x List.mem_cons_self]
            have hSub := ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))
            simp only [maxList] at hSub
            rw [hSub]
        rw [hCongr (s0 :: rest) _ (fun s => prior s * staleDecoyKernel D U qBuf c qTrue s0 o) hEqOn]
        exact maxList_mul_right (s0 :: rest) prior (staleDecoyKernel D U qBuf c qTrue s0 o)
      simp only [bayesSuccessMass, cohortObs, sumList, List.foldr, Nat.add_zero]
      rw [hMax .L1, hMax .L2, ← Nat.mul_add]
      have hSum := hRowConst s0 hs0
      simp only [cohortObs, sumList, List.foldr, Nat.add_zero] at hSum
      rw [hSum]

/-! ### Part 4: Online Recalibration Bounded-Error Guarantee -/

/-- **Theorem T1.6l (Online Recalibration Bounded-Error L1 Bound):**
    If an online estimator bounds per-secret estimation error by
    `natDist (qTrue s) (qHat s) <= eps` for both `s1` and `s2`, then L1 divergence
    on denominator `D * U` is bounded by `2 * (D - qBuf) * (eps * (c s1 + c s2))`. -/
theorem T1_6l_online_recalibration_error_bound {S : Type} (D U qBuf eps : Nat)
    (c qHat qTrue : S → Nat) (s1 s2 : S)
    (hBuf1 : qHat s1 ≤ qBuf) (hBuf2 : qHat s2 ≤ qBuf)
    (hqHat1 : qHat s1 ≤ D) (hqHat2 : qHat s2 ≤ D)
    (hqTrue1 : qTrue s1 ≤ D) (hqTrue2 : qTrue s2 ≤ D)
    (hU1 : c s1 * (D - qHat s1) = U) (hU2 : c s2 * (D - qHat s2) = U)
    (hEps1 : natDist (qTrue s1) (qHat s1) ≤ eps)
    (hEps2 : natDist (qTrue s2) (qHat s2) ≤ eps) :
    l1Div cohortObs (staleDecoyKernel D U qBuf c qTrue s1)
      (staleDecoyKernel D U qBuf c qTrue s2) ≤
      2 * (D - qBuf) * (eps * (c s1 + c s2)) := by
  rw [T1_6l_stale_decoy_exact_l1 D U qBuf c qHat qTrue s1 s2 hBuf1 hBuf2 hU1 hU2]
  have hTri := natDist_triangle ((D - qTrue s1) * c s1) U ((D - qTrue s2) * c s2)
  have hU1' : (D - qHat s1) * c s1 = U := by rw [Nat.mul_comm, hU1]
  have hU2' : (D - qHat s2) * c s2 = U := by rw [Nat.mul_comm, hU2]
  have hd1 : natDist ((D - qTrue s1) * c s1) U ≤ eps * c s1 := by
    rw [← hU1', DecoyRetryEqualization.natDist_mul_right, natDist_sub_left D (qTrue s1) (qHat s1) hqTrue1 hqHat1]
    exact Nat.mul_le_mul_right (c s1) hEps1
  have hd2 : natDist U ((D - qTrue s2) * c s2) ≤ eps * c s2 := by
    rw [← hU2', DecoyRetryEqualization.natDist_mul_right, natDist_sub_left D (qHat s2) (qTrue s2) hqHat2 hqTrue2,
        natDist_comm]
    exact Nat.mul_le_mul_right (c s2) hEps2
  have hSum : natDist ((D - qTrue s1) * c s1) ((D - qTrue s2) * c s2) ≤ eps * (c s1 + c s2) := by
    rw [Nat.mul_add]
    omega
  exact Nat.mul_le_mul_left (2 * (D - qBuf)) hSum

/-- **Theorem T1.6l (Exact Zero Advantage Recovery under Online Recalibration):**
    When online recalibration tracks `qHat s = qTrue s` across all `s ∈ secrets`,
    `(D - qTrue s) * c s = U` is constant, restoring exact 0 L1 divergence and
    exact prior Bayes mass at strictly lower bandwidth than `ObliviousRetry(2)`
    whenever `qBuf < D`. -/
theorem T1_6l_recalibrated_zero_advantage {S : Type}
    (secrets : List S) (prior : S → Nat) (D U qBuf : Nat) (c qTrue : S → Nat)
    (hBuf : ∀ s ∈ secrets, qTrue s ≤ qBuf)
    (hU : ∀ s ∈ secrets, c s * (D - qTrue s) = U) :
    (∀ s1 ∈ secrets, ∀ s2 ∈ secrets,
      l1Div cohortObs (staleDecoyKernel D U qBuf c qTrue s1)
        (staleDecoyKernel D U qBuf c qTrue s2) = 0) ∧
    bayesSuccessMass secrets cohortObs prior (staleDecoyKernel D U qBuf c qTrue) =
      maxList secrets prior * (D * U) := by
  apply T1_6l_proportional_survival_zero_advantage secrets prior D U qBuf U c qTrue qTrue hBuf hU
  intro s hs
  rw [Nat.mul_comm, hU s hs]

/-! ### Part 5: Minimal 4-Secret Counterexamples & Double-Dominance Witness -/

/-- Cofactor vector for `D = 10`, `qHat = [6, 6, 1, 1]` (`D - qHat = [4, 4, 9, 9]`,
    `U = lcm(4, 9) = 36`, `c = [9, 9, 4, 4]`). -/
def cAsym61 (s : Nat) : Nat := if s < 2 then 9 else 4

/-- Drifted timeout vector under uniform additive load spike `Delta = +3`:
    `qTrue = [9, 9, 4, 4]` on `D = 10`. -/
def qDrift94 (s : Nat) : Nat := if s < 2 then 9 else 4

/-- Cofactor vector for recalibrated `qHat' = [9, 9, 4, 4]` on `D = 10`, `U = 36`:
    `D - qHat' = [1, 1, 6, 6]`, so `c' = [36, 36, 6, 6]`. -/
def cRecal94 (s : Nat) : Nat := if s < 2 then 36 else 6

/-- **Theorem T1.6l (Counterexample 1 — Uniform Additive Load Spike Breaks Stale T1.6k):**
    With `D = 10`, `U = 36` (`D * U = 360`), stale `qHat = [6, 6, 1, 1]`,
    ceiling `qBuf = 6`, and secret-independent uniform load spike `Delta = +3`
    (`qTrue = [9, 9, 4, 4]`):
    - Exact L1 divergence jumps from 0 to `120 / 360` (`1/3`),
    - Single-turn Bayes success mass is `420 / 1440` (29.17% vs. 25.0% prior, +4.17 pp). -/
theorem T1_6l_counterexample_stale_uniform_drift :
    l1Div cohortObs (staleDecoyKernel 10 36 6 cAsym61 qDrift94 0)
      (staleDecoyKernel 10 36 6 cAsym61 qDrift94 2) = 120 ∧
    bayesSuccessMass S4 cohortObs prior4 (staleDecoyKernel 10 36 6 cAsym61 qDrift94) = 420 ∧
    maxList S4 prior4 * (10 * 36) = 360 ∧
    bayesSuccessMass S4 cohortObs prior4 (staleDecoyKernel 10 36 6 cAsym61 qDrift94) >
      maxList S4 prior4 * (10 * 36) := by
  decide

/-- **Theorem T1.6l (Counterexample 2 — Safety-Margin Buffer Attenuates Halfway but Still Leaks & Loses to Online Recalibration):**
    Raising the ceiling from `qBuf = 6` to `qBuf = 8` (`SafetyMargin-80`) under the
    same uniform drift `Delta = +3`:
    - Halves L1 divergence from `120` to `60` (exact linear attenuation `(10-8)/(10-6) = 1/2`),
    - Still leaks Bayes mass `390 / 1440` (27.08%, +2.08 pp > 360 prior),
    - Spends aggregate 4-secret expected slot numerator `2748` (`1.908x k`),
    - Strictly WORSE in BOTH privacy (`60 > 0`) AND bandwidth (`2748 > 2736`) than
      `OnlineRecalibrated` (`qHat' = [9,9,4,4]`, `qBuf = 9`: `L1 = 0`, `Bayes = 360`,
      bandwidth numerator `2736 = 1.900x k < 2880 = 2.000x k`). -/
theorem T1_6l_counterexample_safety_margin_vs_recalibration :
    l1Div cohortObs (staleDecoyKernel 10 36 8 cAsym61 qDrift94 0)
      (staleDecoyKernel 10 36 8 cAsym61 qDrift94 2) = 60 ∧
    bayesSuccessMass S4 cohortObs prior4 (staleDecoyKernel 10 36 8 cAsym61 qDrift94) = 390 ∧
    bayesSuccessMass S4 cohortObs prior4 (staleDecoyKernel 10 36 8 cAsym61 qDrift94) > 360 ∧
    l1Div cohortObs (staleDecoyKernel 10 36 9 cRecal94 qDrift94 0)
      (staleDecoyKernel 10 36 9 cRecal94 qDrift94 2) = 0 ∧
    bayesSuccessMass S4 cohortObs prior4 (staleDecoyKernel 10 36 9 cRecal94 qDrift94) = 360 ∧
    sumList S4 (fun s => 360 + staleDecoyKernel 10 36 8 cAsym61 qDrift94 s .L2) = 2748 ∧
    sumList S4 (fun s => 360 + staleDecoyKernel 10 36 9 cRecal94 qDrift94 s .L2) = 2736 ∧
    4 * (360 + 360) = 2880 ∧
    2736 < 2748 ∧
    2748 < 2880 := by
  decide

/-- Proportional survival drift witness on `D = 20`, `qHat = [12, 12, 2, 2]`
    (`D - qHat = [8, 8, 18, 18]`, `U = 72`, `c = [9, 9, 4, 4]`),
    survival scaled by `1/2` => `qTrue = [16, 16, 11, 11]` (`D - qTrue = [4, 4, 9, 9]`). -/
def qPropDrift (s : Nat) : Nat := if s < 2 then 16 else 11

/-- **Theorem T1.6l (Proportional Survival Drift Witness — Zero Leakage without Recalibration):**
    Under proportional survival scaling (`1/2` survival across all secrets) with stale
    ceiling `qBuf = 12` (`D = 20`, `U = 72`, `D * U = 1440`):
    - Exact L1 divergence remains `0`,
    - Bayes success mass stays at exact prior `1440 / 5760` (25.0%, 0.0 pp),
    - Expected bandwidth is `1.80x k` (`10368 / 5760 < 11520 / 5760 = 2.00x k`). -/
theorem T1_6l_proportional_drift_witness :
    l1Div cohortObs (staleDecoyKernel 20 72 12 cAsym61 qPropDrift 0)
      (staleDecoyKernel 20 72 12 cAsym61 qPropDrift 2) = 0 ∧
    bayesSuccessMass S4 cohortObs prior4 (staleDecoyKernel 20 72 12 cAsym61 qPropDrift) = 1440 ∧
    maxList S4 prior4 * (20 * 72) = 1440 ∧
    sumList S4 (fun s => 1440 + staleDecoyKernel 20 72 12 cAsym61 qPropDrift s .L2) = 10368 ∧
    4 * (1440 + 1440) = 11520 ∧
    10368 < 11520 := by
  decide

end AC.DriftDecoyEqualization
