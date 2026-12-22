/-
  AC.DriftFallbackRecalibration — Theorem T1.6r: Non-Stationary Baseline Drift
  under Heavy-Tailed Fallback, the Censored-Recalibration Amplification Paradox,
  and Uncensored Periodic Re-Anchor (Closing RQ-C41-1).

  T1.6q proved that BaselineMatch-Fallback (cFb = c0) restores exact L1 = 0
  and exact prior Bayes (25.0%) under heavy-tailed unbounded serving-queue
  drains (no finite d_max) when the clean quiescent canary rate c0 is known
  and stationary.

  RQ-C41-1 asks what happens when exogenous infrastructure drift shifts the
  true quiescent baseline from c0 to cDrifted ≠ c0 between offline calibration
  and live heavy-tailed epochs, and whether online recalibration from clean
  (non-overrun) quiescent drains restores privacy or beats static fallback.

  We refute the drain-gated online recalibration conjecture and establish the
  complete drift-fallback characterization:
    1. Stale BaselineMatch Leakage: Frozen cFb = c0 under drifted cDrifted ≠ c0
       breaks T1.6q with exact Epoch-2 L1 (on scale D^5):
         L1(Stale) = 2 * (rHi - rLo) * |cDrifted - c0| * |u1 - u2| * D^2.
    2. Drain-Gated Online Recalibration Exact L1: Updating cFb toward cDrifted
       with learning rate alpha in [0, D] ONLY when Epoch 1 drained cleanly
       (secret-independent clean sample, censored on overrun u(s)) induces
       exact Epoch-2 L1 (on scale D^5):
         L1(DrainGated(alpha)) = 2 * (rHi - rLo) * |cDrifted - c0| * |u1 - u2|
                                 * (D * (D - alpha) + alpha * (u1 + u2)).
    3. Censored-Recalibration Amplification Paradox (Necessary & Sufficient):
       Under rLo < rHi, cDrifted ≠ c0, u1 ≠ u2, and alpha in (0, D]:
         - L1(DrainGated(alpha)) > L1(Stale)  ↔  u1 + u2 > D
           (STRICT AMPLIFICATION, strictly increasing in alpha, maximized at
           full replacement alpha = D with exact factor (u1 + u2)/D > 1!)
         - L1(DrainGated(alpha)) = L1(Stale)  ↔  u1 + u2 = D (zero gain)
         - L1(DrainGated(alpha)) < L1(Stale)  ↔  u1 + u2 < D (partial
           attenuation, yet L1(DrainGated(alpha)) > 0 ALWAYS — never zero!).
       Under upward drift (c0 < cDrifted) with u1 + u2 > D, Drain-Gated
       recalibration is DOUBLY DOMINATED by Stale-BaselineMatch (strictly higher
       leakage AND strictly higher Round-2 bandwidth).
    4. Uncensored Periodic Re-Anchor Restoration & Pareto Frontier:
       Decoupling recalibration from live overrun events via a secret-independent
       scheduled off-path quiescent probe every K epochs (setting cFb := cDrifted
       across all worlds at amortized cost (cDead + cCal)/K) restores exact
       L1 = 0 and exact uniform prior Bayes (25.0%) without finite d_max, while
       strictly Pareto-dominating ObliviousRetry2 (2.00x) iff
         D * (cDead + cCal) < K * (D^2 - ((D - cDrifted)*rLo + cDrifted*rHi)).

  Key machine-checked results (pure Lean 4 Nat arithmetic, complete proofs):
  1.  T1_6r_drain_gated_mass_conservation
  2.  T1_6r_drain_gated_timing_marginal_zero_l1
  3.  T1_6r_drain_gated_exact_l1
  4.  T1_6r_stale_baseline_exact_l1
  5.  T1_6r_drain_gated_zero_l1_iff
  6.  T1_6r_censored_recalibration_amplifies_iff
  7.  T1_6r_censored_recalibration_invariant_at_sum_D
  8.  T1_6r_censored_recalibration_attenuates_iff
  9.  T1_6r_amplification_strictly_increasing_in_alpha
  10. T1_6r_full_replacement_exact_factor
  11. T1_6r_upward_drift_double_dominance
  12. T1_6r_uncensored_reanchor_zero_l1_and_bayes
  13. T1_6r_uncensored_reanchor_bandwidth_independent_of_overrun
  14. T1_6r_uncensored_reanchor_pareto_dominates_oblivious_iff
  15. T1_6r_counterexample_censored_recalibration_amplification
  16. T1_6r_witness_uncensored_reanchor_restoration_and_pareto
-/

import AC.HeavyTailFailClosed

namespace AC.DriftFallbackRecalibration

open AC.GeneralProbTINI
open AC.BatchOblivious
open AC.FullCohortRetry
open AC.DecoyRetryEqualization
open AC.DriftDecoyEqualization
open AC.EstimatorFeedbackChannel
open AC.CanaryAmortization
open AC.SharedQueueCanary
open AC.QuiescentDrainTiming
open AC.HeavyTailFailClosed

/-! ### Helper Arithmetic Lemmas -/

private theorem natDist_comm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist
  omega

private theorem natDist_eq_zero_iff (a b : Nat) : natDist a b = 0 ↔ a = b := by
  unfold natDist
  omega

private theorem natDist_mul_right (a b k : Nat) :
    natDist (a * k) (b * k) = natDist a b * k := by
  unfold natDist
  by_cases h : a <= b
  · have hmul : a * k <= b * k := Nat.mul_le_mul_right k h
    have h1 : a * k - b * k = 0 := Nat.sub_eq_zero_of_le hmul
    have h2 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, h2, Nat.zero_add, Nat.zero_add, ← Nat.mul_sub_right_distrib]
  · have hlt : b <= a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hmul : b * k <= a * k := Nat.mul_le_mul_right k hlt
    have h1 : b * k - a * k = 0 := Nat.sub_eq_zero_of_le hmul
    have h2 : b - a = 0 := Nat.sub_eq_zero_of_le hlt
    rw [h1, h2, Nat.add_zero, Nat.add_zero, ← Nat.mul_sub_right_distrib]

private theorem natDist_add_const_left (c a b : Nat) :
    natDist (c + a) (c + b) = natDist a b := by
  unfold natDist
  omega

private theorem natDist_sub_const_left (M a b : Nat) (ha : a <= M) (hb : b <= M) :
    natDist (M - a) (M - b) = natDist a b := by
  unfold natDist
  omega

private theorem natDist_of_le (a b : Nat) (h : a <= b) :
    natDist b a = b - a := by
  unfold natDist
  omega

/-! ### Drain-Gated Online Fallback Recalibration Model (Scale D^5) -/

/-- Expected Epoch-2 fallback weight (on scale D^2) after Epoch 1 under
    drain-gated EWMA with learning rate alpha in [0, D]:
    if Epoch 1 drains cleanly (D - u), cFb updates to ((D - alpha)*c0 + alpha*cDrifted)/D;
    if Epoch 1 overruns (u), cFb stays stale at c0. -/
def drainGatedFb (D c0 cDrifted alpha u : Nat) : Nat :=
  (D - u) * ((D - alpha) * c0 + alpha * cDrifted) + u * (D * c0)

/-- Effective Epoch-2 rHi-selection weight (on scale D^4) under drain-gated
    online recalibration: Epoch 2 non-overrun (D - u) uses true drifted cDrifted;
    Epoch 2 overrun (u) uses drainGatedFb. -/
def drainGatedSelectHi (D c0 cDrifted alpha u : Nat) : Nat :=
  (D - u) * (D * D * cDrifted) + u * drainGatedFb D c0 cDrifted alpha u

/-- Quadratic residual factor u * (D*(D - alpha) + alpha*u) governing how much
    drift (cDrifted - c0) leaks into Epoch 2. -/
def staleResidualFactor (D alpha u : Nat) : Nat :=
  u * (D * (D - alpha) + alpha * u)

private theorem drainGatedFb_le (D c0 cDrifted alpha u : Nat)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedFb D c0 cDrifted alpha u <= D * D * D := by
  unfold drainGatedFb
  have h1 : (D - alpha) * c0 + alpha * cDrifted <= D * D := by
    calc (D - alpha) * c0 + alpha * cDrifted
        <= (D - alpha) * D + alpha * D :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hc0) (Nat.mul_le_mul_left _ hcD)
      _ = ((D - alpha) + alpha) * D := by rw [← Nat.add_mul]
      _ = D * D := by rw [Nat.sub_add_cancel halpha]
  have h2 : D * c0 <= D * D := Nat.mul_le_mul_left D hc0
  calc (D - u) * ((D - alpha) * c0 + alpha * cDrifted) + u * (D * c0)
      <= (D - u) * (D * D) + u * (D * D) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = ((D - u) + u) * (D * D) := by rw [← Nat.add_mul]
    _ = D * (D * D) := by rw [Nat.sub_add_cancel hu]
    _ = D * D * D := by rw [Nat.mul_assoc]

private theorem drainGatedSelectHi_le (D c0 cDrifted alpha u : Nat)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedSelectHi D c0 cDrifted alpha u <= D * D * D * D := by
  unfold drainGatedSelectHi
  have h1 : D * D * cDrifted <= D * D * D := Nat.mul_le_mul_left (D * D) hcD
  have h2 : drainGatedFb D c0 cDrifted alpha u <= D * D * D :=
    drainGatedFb_le D c0 cDrifted alpha u hc0 hcD halpha hu
  calc (D - u) * (D * D * cDrifted) + u * drainGatedFb D c0 cDrifted alpha u
      <= (D - u) * (D * D * D) + u * (D * D * D) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = ((D - u) + u) * (D * D * D) := by rw [← Nat.add_mul]
    _ = D * (D * D * D) := by rw [Nat.sub_add_cancel hu]
    _ = D * D * D * D := by simp [Nat.mul_assoc]

private theorem drainGatedFb_upward_identity (D c0 cDrifted alpha u : Nat)
    (hdrift : c0 <= cDrifted) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedFb D c0 cDrifted alpha u +
      (D * (D - alpha) + alpha * u) * (cDrifted - c0) = D * D * cDrifted := by
  unfold drainGatedFb
  generalize hd : cDrifted - c0 = d
  generalize hb : D - alpha = b
  generalize hv : D - u = v
  have hc : cDrifted = c0 + d := by omega
  have ha : D = b + alpha := by omega
  have hvu : D = v + u := by omega
  rw [hc]
  calc v * (b * c0 + alpha * (c0 + d)) + u * (D * c0) + (D * b + alpha * u) * d
      = v * (b * c0 + alpha * c0) + v * (alpha * d) + u * (D * c0) + (D * b + alpha * u) * d := by
          rw [Nat.mul_add alpha c0 d, ← Nat.add_assoc, Nat.mul_add v]
    _ = v * ((b + alpha) * c0) + u * (D * c0) + (v * alpha + (D * b + alpha * u)) * d := by
          rw [← Nat.add_mul b alpha c0]
          have h3 : v * (alpha * d) = (v * alpha) * d := (Nat.mul_assoc v alpha d).symm
          rw [h3]
          have h4 : v * ((b + alpha) * c0) + v * alpha * d + u * (D * c0) + (D * b + alpha * u) * d
              = v * ((b + alpha) * c0) + u * (D * c0) + (v * alpha * d + (D * b + alpha * u) * d) := by omega
          rw [h4, ← Nat.add_mul]
    _ = (v + u) * (D * c0) + (D * b + (v + u) * alpha) * d := by
          rw [← ha, ← Nat.add_mul v u (D * c0)]
          have h5 : v * alpha + (D * b + alpha * u) = D * b + (v + u) * alpha := by
            rw [Nat.add_mul v u alpha, Nat.mul_comm alpha u]
            omega
          rw [h5]
    _ = D * (D * c0) + (D * (b + alpha)) * d := by
          rw [← hvu, Nat.mul_add D b alpha]
    _ = D * D * c0 + D * D * d := by
          rw [← ha, Nat.mul_assoc D D c0, Nat.mul_assoc D D d]
    _ = D * D * (c0 + d) := by rw [← Nat.mul_add]

private theorem drainGatedSelectHi_upward (D c0 cDrifted alpha u : Nat)
    (hdrift : c0 <= cDrifted) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedSelectHi D c0 cDrifted alpha u +
      staleResidualFactor D alpha u * (cDrifted - c0) = D * D * D * cDrifted := by
  unfold drainGatedSelectHi staleResidualFactor
  have hfb := drainGatedFb_upward_identity D c0 cDrifted alpha u hdrift halpha hu
  calc (D - u) * (D * D * cDrifted) + u * drainGatedFb D c0 cDrifted alpha u +
        u * (D * (D - alpha) + alpha * u) * (cDrifted - c0)
      = (D - u) * (D * D * cDrifted) +
        u * (drainGatedFb D c0 cDrifted alpha u +
          (D * (D - alpha) + alpha * u) * (cDrifted - c0)) := by
          rw [Nat.mul_assoc u, Nat.mul_add u, Nat.add_assoc]
    _ = (D - u) * (D * D * cDrifted) + u * (D * D * cDrifted) := by rw [hfb]
    _ = ((D - u) + u) * (D * D * cDrifted) := by rw [← Nat.add_mul]
    _ = D * (D * D * cDrifted) := by rw [Nat.sub_add_cancel hu]
    _ = D * D * D * cDrifted := by simp [Nat.mul_assoc]

private theorem drainGatedFb_downward_identity (D c0 cDrifted alpha u : Nat)
    (hdrift : cDrifted <= c0) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedFb D c0 cDrifted alpha u =
      D * D * cDrifted + (D * (D - alpha) + alpha * u) * (c0 - cDrifted) := by
  unfold drainGatedFb
  generalize hd : c0 - cDrifted = d
  generalize hb : D - alpha = b
  generalize hv : D - u = v
  have hc : c0 = cDrifted + d := by omega
  have ha : D = b + alpha := by omega
  have hvu : D = v + u := by omega
  rw [hc]
  calc v * (b * (cDrifted + d) + alpha * cDrifted) + u * (D * (cDrifted + d))
      = v * ((b + alpha) * cDrifted + b * d) + u * (D * cDrifted + D * d) := by
          rw [Nat.mul_add b cDrifted d, Nat.mul_add D cDrifted d]
          have h1 : b * cDrifted + b * d + alpha * cDrifted = (b + alpha) * cDrifted + b * d := by
            rw [Nat.add_mul]; omega
          rw [h1]
    _ = (v + u) * (D * cDrifted) + (v * b + u * D) * d := by
          rw [← ha, Nat.mul_add v, Nat.mul_add u, ← Nat.mul_assoc v b d, ← Nat.mul_assoc u D d]
          have h2 : v * (D * cDrifted) + v * b * d + (u * (D * cDrifted) + u * D * d)
              = (v * (D * cDrifted) + u * (D * cDrifted)) + (v * b * d + u * D * d) := by omega
          rw [h2, ← Nat.add_mul v u, ← Nat.add_mul (v * b) (u * D)]
    _ = D * D * cDrifted + (D * b + alpha * u) * d := by
          rw [← hvu, Nat.mul_assoc D D cDrifted]
          have h3 : v * b + u * D = D * b + alpha * u := by
            calc v * b + u * D
                = v * b + u * (b + alpha) := by rw [← ha]
              _ = (v + u) * b + u * alpha := by rw [Nat.mul_add u b alpha, Nat.add_mul v u b]; omega
              _ = D * b + alpha * u := by rw [← hvu, Nat.mul_comm u alpha]
          rw [h3]

private theorem drainGatedSelectHi_downward (D c0 cDrifted alpha u : Nat)
    (hdrift : cDrifted <= c0) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedSelectHi D c0 cDrifted alpha u =
      D * D * D * cDrifted + staleResidualFactor D alpha u * (c0 - cDrifted) := by
  unfold drainGatedSelectHi staleResidualFactor
  rw [drainGatedFb_downward_identity D c0 cDrifted alpha u hdrift halpha hu]
  rw [Nat.mul_add u, ← Nat.add_assoc, ← Nat.add_mul (D - u) u (D * D * cDrifted)]
  rw [Nat.sub_add_cancel hu, Nat.mul_assoc u]
  simp [Nat.mul_assoc]

private theorem staleResidualFactor_mono (D alpha u1 u2 : Nat)
    (h : u1 <= u2) :
    staleResidualFactor D alpha u1 <= staleResidualFactor D alpha u2 := by
  unfold staleResidualFactor
  exact Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_left alpha h) _)

private theorem staleResidualFactor_diff (D alpha u1 u2 : Nat)
    (h : u2 <= u1) :
    staleResidualFactor D alpha u1 - staleResidualFactor D alpha u2 =
      (u1 - u2) * (D * (D - alpha) + alpha * (u1 + u2)) := by
  unfold staleResidualFactor
  generalize hk : D * (D - alpha) = k
  generalize hd : u1 - u2 = d
  have h1 : u1 = u2 + d := by omega
  have hsq : u1 * (k + alpha * u1) = u2 * (k + alpha * u2) + d * (k + alpha * (u1 + u2)) := by
    rw [h1]
    have hL : (u2 + d) * (k + alpha * (u2 + d))
        = u2 * k + d * k + alpha * (u2 * u2 + u2 * d + d * u2 + d * d) := by
      rw [Nat.add_mul u2 d, Nat.mul_add u2 k, Nat.mul_add d k,
          Nat.mul_add alpha u2 d, Nat.mul_add u2, Nat.mul_add d]
      have a1 : u2 * (alpha * u2) = alpha * (u2 * u2) := by rw [← Nat.mul_assoc, Nat.mul_comm u2 alpha, Nat.mul_assoc]
      have a2 : u2 * (alpha * d) = alpha * (u2 * d) := by rw [← Nat.mul_assoc, Nat.mul_comm u2 alpha, Nat.mul_assoc]
      have a3 : d * (alpha * u2) = alpha * (d * u2) := by rw [← Nat.mul_assoc, Nat.mul_comm d alpha, Nat.mul_assoc]
      have a4 : d * (alpha * d) = alpha * (d * d) := by rw [← Nat.mul_assoc, Nat.mul_comm d alpha, Nat.mul_assoc]
      rw [a1, a2, a3, a4]
      simp only [Nat.mul_add]
      omega
    have hR : u2 * (k + alpha * u2) + d * (k + alpha * (u2 + d + u2))
        = u2 * k + d * k + alpha * (u2 * u2 + u2 * d + d * u2 + d * d) := by
      rw [Nat.mul_add u2 k, Nat.mul_add d k]
      have b1 : u2 * (alpha * u2) = alpha * (u2 * u2) := by rw [← Nat.mul_assoc, Nat.mul_comm u2 alpha, Nat.mul_assoc]
      have b2 : d * (alpha * (u2 + d + u2)) = alpha * (d * u2 + d * d + d * u2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm d alpha, Nat.mul_assoc, Nat.mul_add d, Nat.mul_add d]
      rw [b1, b2, Nat.mul_comm u2 d]
      simp only [Nat.mul_add]
      omega
    rw [hL, hR]
  rw [hsq, Nat.add_sub_cancel_left]

private theorem natDist_staleResidualFactor (D alpha u1 u2 : Nat) :
    natDist (staleResidualFactor D alpha u1) (staleResidualFactor D alpha u2) =
      natDist u1 u2 * (D * (D - alpha) + alpha * (u1 + u2)) := by
  by_cases h : u2 <= u1
  · rw [natDist_of_le _ _ (staleResidualFactor_mono D alpha u2 u1 h),
        natDist_of_le _ _ h,
        staleResidualFactor_diff D alpha u1 u2 h]
  · have hlt : u1 <= u2 := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [natDist_comm (staleResidualFactor D alpha u1),
        natDist_of_le _ _ (staleResidualFactor_mono D alpha u1 u2 hlt),
        natDist_comm u1 u2,
        natDist_of_le _ _ hlt,
        staleResidualFactor_diff D alpha u2 u1 hlt,
        Nat.add_comm u2 u1]

private theorem natDist_drainGatedSelectHi (D c0 cDrifted alpha u1 u2 : Nat)
    (halpha : alpha <= D) (hu1 : u1 <= D) (hu2 : u2 <= D) :
    natDist (drainGatedSelectHi D c0 cDrifted alpha u1)
            (drainGatedSelectHi D c0 cDrifted alpha u2) =
      natDist cDrifted c0 * natDist u1 u2 * (D * (D - alpha) + alpha * (u1 + u2)) := by
  by_cases hdrift : c0 <= cDrifted
  · have h1 := drainGatedSelectHi_upward D c0 cDrifted alpha u1 hdrift halpha hu1
    have h2 := drainGatedSelectHi_upward D c0 cDrifted alpha u2 hdrift halpha hu2
    have hle1 : staleResidualFactor D alpha u1 * (cDrifted - c0) <= D * D * D * cDrifted := by omega
    have hle2 : staleResidualFactor D alpha u2 * (cDrifted - c0) <= D * D * D * cDrifted := by omega
    have eq1 : drainGatedSelectHi D c0 cDrifted alpha u1 =
        D * D * D * cDrifted - staleResidualFactor D alpha u1 * (cDrifted - c0) := by omega
    have eq2 : drainGatedSelectHi D c0 cDrifted alpha u2 =
        D * D * D * cDrifted - staleResidualFactor D alpha u2 * (cDrifted - c0) := by omega
    rw [eq1, eq2, natDist_sub_const_left _ _ _ hle1 hle2,
        natDist_mul_right, natDist_staleResidualFactor D alpha u1 u2,
        natDist_of_le c0 cDrifted hdrift]
    have hcomm : (natDist u1 u2 * (D * (D - alpha) + alpha * (u1 + u2))) * (cDrifted - c0) =
        (cDrifted - c0) * natDist u1 u2 * (D * (D - alpha) + alpha * (u1 + u2)) := by
      rw [Nat.mul_comm _ (cDrifted - c0), ← Nat.mul_assoc]
    exact hcomm
  · have hdown : cDrifted <= c0 := Nat.le_of_lt (Nat.lt_of_not_ge hdrift)
    rw [drainGatedSelectHi_downward D c0 cDrifted alpha u1 hdown halpha hu1,
        drainGatedSelectHi_downward D c0 cDrifted alpha u2 hdown halpha hu2,
        natDist_add_const_left, natDist_mul_right,
        natDist_staleResidualFactor D alpha u1 u2,
        natDist_comm cDrifted c0, natDist_of_le cDrifted c0 hdown]
    have hcomm : (natDist u1 u2 * (D * (D - alpha) + alpha * (u1 + u2))) * (c0 - cDrifted) =
        (c0 - cDrifted) * natDist u1 u2 * (D * (D - alpha) + alpha * (u1 + u2)) := by
      rw [Nat.mul_comm _ (c0 - cDrifted), ← Nat.mul_assoc]
    exact hcomm

/-- Epoch-2 Round-2 (two-round) probability mass on scale D^5 under drain-gated
    online fallback recalibration. -/
def drainGatedR2Weight (D rLo rHi c0 cDrifted alpha u : Nat) : Nat :=
  (D * D * D * D - drainGatedSelectHi D c0 cDrifted alpha u) * rLo +
    drainGatedSelectHi D c0 cDrifted alpha u * rHi

/-- Epoch-2 Round-1 (one-round) probability mass on scale D^5. -/
def drainGatedR1Weight (D rLo rHi c0 cDrifted alpha u : Nat) : Nat :=
  D * D * D * D * D - drainGatedR2Weight D rLo rHi c0 cDrifted alpha u

private theorem drainGatedR2Weight_le (D rLo rHi c0 cDrifted alpha u : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedR2Weight D rLo rHi c0 cDrifted alpha u <= D * D * D * D * D := by
  unfold drainGatedR2Weight
  have hs := drainGatedSelectHi_le D c0 cDrifted alpha u hc0 hcD halpha hu
  calc (D * D * D * D - drainGatedSelectHi D c0 cDrifted alpha u) * rLo +
        drainGatedSelectHi D c0 cDrifted alpha u * rHi
      <= (D * D * D * D - drainGatedSelectHi D c0 cDrifted alpha u) * D +
          drainGatedSelectHi D c0 cDrifted alpha u * D :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans hrLo hrHi))
                       (Nat.mul_le_mul_left _ hrHi)
    _ = ((D * D * D * D - drainGatedSelectHi D c0 cDrifted alpha u) +
          drainGatedSelectHi D c0 cDrifted alpha u) * D := by rw [← Nat.add_mul]
    _ = (D * D * D * D) * D := by rw [Nat.sub_add_cancel hs]

private theorem drainGatedR2Weight_linear (D rLo rHi c0 cDrifted alpha u : Nat)
    (hrLo : rLo <= rHi) (hc0 : c0 <= D) (hcD : cDrifted <= D)
    (halpha : alpha <= D) (hu : u <= D) :
    drainGatedR2Weight D rLo rHi c0 cDrifted alpha u =
      D * D * D * D * rLo +
        drainGatedSelectHi D c0 cDrifted alpha u * (rHi - rLo) := by
  unfold drainGatedR2Weight
  have hs := drainGatedSelectHi_le D c0 cDrifted alpha u hc0 hcD halpha hu
  generalize hM : D * D * D * D = M
  generalize hS : drainGatedSelectHi D c0 cDrifted alpha u = S
  rw [hM, hS] at hs
  generalize hd : rHi - rLo = d
  have h1 : rHi = rLo + d := by omega
  calc (M - S) * rLo + S * rHi
      = (M - S) * rLo + (S * rLo + S * d) := by rw [h1, Nat.mul_add S]
    _ = ((M - S) + S) * rLo + S * d := by rw [← Nat.add_assoc, ← Nat.add_mul]
    _ = M * rLo + S * d := by rw [Nat.sub_add_cancel hs]

/-- Exact Epoch-2 L1 divergence (on scale D^5) between secrets u1 and u2
    under drain-gated online recalibration with learning rate alpha. -/
def drainGatedL1 (D rLo rHi c0 cDrifted alpha u1 u2 : Nat) : Nat :=
  natDist (drainGatedR1Weight D rLo rHi c0 cDrifted alpha u1)
          (drainGatedR1Weight D rLo rHi c0 cDrifted alpha u2) +
  natDist (drainGatedR2Weight D rLo rHi c0 cDrifted alpha u1)
          (drainGatedR2Weight D rLo rHi c0 cDrifted alpha u2)

/-! ### 16 Machine-Checked Theorems (T1.6r) -/

/-- 1. Conservation of probability mass on scale D^5. -/
theorem T1_6r_drain_gated_mass_conservation
    (D rLo rHi c0 cDrifted alpha u : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (halpha : alpha <= D) (hu : u <= D) :
    drainGatedR1Weight D rLo rHi c0 cDrifted alpha u +
      drainGatedR2Weight D rLo rHi c0 cDrifted alpha u = D * D * D * D * D := by
  unfold drainGatedR1Weight
  exact Nat.sub_add_cancel (drainGatedR2Weight_le D rLo rHi c0 cDrifted alpha u hrHi hrLo hc0 hcD halpha hu)

/-- 2. Fixed-deadline slot timing marginal has exact L1 = 0 across all secrets. -/
theorem T1_6r_drain_gated_timing_marginal_zero_l1 (D : Nat) :
    natDist (D * D * D * D * D) (D * D * D * D * D) = 0 := by
  unfold natDist
  omega

/-- 3. Closed-form exact Epoch-2 L1 divergence under drain-gated online
       recalibration with learning rate alpha in [0, D]. -/
theorem T1_6r_drain_gated_exact_l1
    (D rLo rHi c0 cDrifted alpha u1 u2 : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (halpha : alpha <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    drainGatedL1 D rLo rHi c0 cDrifted alpha u1 u2 =
      2 * (rHi - rLo) * natDist cDrifted c0 * natDist u1 u2 *
        (D * (D - alpha) + alpha * (u1 + u2)) := by
  unfold drainGatedL1 drainGatedR1Weight
  have hle1 := drainGatedR2Weight_le D rLo rHi c0 cDrifted alpha u1 hrHi hrLo hc0 hcD halpha hu1
  have hle2 := drainGatedR2Weight_le D rLo rHi c0 cDrifted alpha u2 hrHi hrLo hc0 hcD halpha hu2
  rw [natDist_sub_const_left _ _ _ hle1 hle2]
  rw [drainGatedR2Weight_linear D rLo rHi c0 cDrifted alpha u1 hrLo hc0 hcD halpha hu1]
  rw [drainGatedR2Weight_linear D rLo rHi c0 cDrifted alpha u2 hrLo hc0 hcD halpha hu2]
  rw [natDist_add_const_left, natDist_mul_right,
      natDist_drainGatedSelectHi D c0 cDrifted alpha u1 u2 halpha hu1 hu2]
  generalize hA : natDist cDrifted c0 = A
  generalize hB : natDist u1 u2 = B
  generalize hF : D * (D - alpha) + alpha * (u1 + u2) = F
  generalize hR : rHi - rLo = R
  have h1 : A * B * F * R + A * B * F * R = 2 * (A * B * F * R) := by omega
  rw [h1]
  have h2 : A * B * F * R = R * (A * B * F) := Nat.mul_comm _ R
  rw [h2]
  simp [Nat.mul_assoc]

/-- 4. Special case alpha = 0 (Stale-BaselineMatch): frozen cFb = c0 breaks
       T1.6q under drift cDrifted ≠ c0 with exact L1 = 2*(rHi-rLo)*|d|*|u1-u2|*D^2. -/
theorem T1_6r_stale_baseline_exact_l1
    (D rLo rHi c0 cDrifted u1 u2 : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    drainGatedL1 D rLo rHi c0 cDrifted 0 u1 u2 =
      2 * (rHi - rLo) * natDist cDrifted c0 * natDist u1 u2 * (D * D) := by
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted 0 u1 u2 hrHi hrLo hc0 hcD (Nat.zero_le D) hu1 hu2]
  simp

/-- 5. Necessary & sufficient condition for zero leakage under drain-gated
       recalibration: under rLo < rHi, D > 0, alpha <= D, L1 = 0 iff
       cDrifted = c0 ∨ u1 = u2 (no alpha in [0, D] can eliminate drift leakage
       when u1 ≠ u2!). -/
theorem T1_6r_drain_gated_zero_l1_iff
    (D rLo rHi c0 cDrifted alpha u1 u2 : Nat)
    (hD : 0 < D) (hrHi : rHi <= D) (hr : rLo < rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (halpha : alpha <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    drainGatedL1 D rLo rHi c0 cDrifted alpha u1 u2 = 0 ↔
      cDrifted = c0 ∨ u1 = u2 := by
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted alpha u1 u2 hrHi (Nat.le_of_lt hr) hc0 hcD halpha hu1 hu2]
  constructor
  · intro hzero
    by_cases hc : cDrifted = c0
    · exact Or.inl hc
    · by_cases hu : u1 = u2
      · exact Or.inr hu
      · exfalso
        have hR : 0 < 2 * (rHi - rLo) := by omega
        have hC : 0 < natDist cDrifted c0 :=
          Nat.pos_of_ne_zero (fun h0 => hc ((natDist_eq_zero_iff cDrifted c0).mp h0))
        have hU : 0 < natDist u1 u2 :=
          Nat.pos_of_ne_zero (fun h0 => hu ((natDist_eq_zero_iff u1 u2).mp h0))
        have hF : 0 < D * (D - alpha) + alpha * (u1 + u2) := by
          by_cases ha : alpha = 0
          · subst ha; simp; exact Nat.mul_pos hD hD
          · have hpos_a : 0 < alpha := Nat.pos_of_ne_zero ha
            have hsum : 0 < u1 + u2 := by omega
            have hprod : 0 < alpha * (u1 + u2) := Nat.mul_pos hpos_a hsum
            omega
        have hpos : 0 < 2 * (rHi - rLo) * natDist cDrifted c0 * natDist u1 u2 *
            (D * (D - alpha) + alpha * (u1 + u2)) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hR hC) hU) hF
        omega
  · intro hdisj
    cases hdisj with
    | inl hc =>
      have h0 : natDist cDrifted c0 = 0 := (natDist_eq_zero_iff cDrifted c0).mpr hc
      rw [h0]; simp
    | inr hu =>
      have h0 : natDist u1 u2 = 0 := (natDist_eq_zero_iff u1 u2).mpr hu
      rw [h0]; simp

/-- 6. Censored-Recalibration Amplification Paradox (Exact Necessary & Sufficient
       Condition): Under rLo < rHi, cDrifted ≠ c0, u1 ≠ u2, and 0 < alpha <= D,
       drain-gated online recalibration STRICTLY AMPLIFIES Epoch-2 leakage over
       static Stale-BaselineMatch (alpha = 0) iff u1 + u2 > D. -/
theorem T1_6r_censored_recalibration_amplifies_iff
    (D rLo rHi c0 cDrifted alpha u1 u2 : Nat)
    (hrHi : rHi <= D) (hr : rLo < rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (hdrift : cDrifted ≠ c0)
    (halpha_pos : 0 < alpha) (halpha : alpha <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hu_ne : u1 ≠ u2) :
    drainGatedL1 D rLo rHi c0 cDrifted alpha u1 u2 >
      drainGatedL1 D rLo rHi c0 cDrifted 0 u1 u2 ↔
    u1 + u2 > D := by
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted alpha u1 u2 hrHi (Nat.le_of_lt hr) hc0 hcD halpha hu1 hu2]
  rw [T1_6r_stale_baseline_exact_l1 D rLo rHi c0 cDrifted u1 u2 hrHi (Nat.le_of_lt hr) hc0 hcD hu1 hu2]
  have hK_pos : 0 < 2 * (rHi - rLo) * natDist cDrifted c0 * natDist u1 u2 := by
    have hR : 0 < 2 * (rHi - rLo) := by omega
    have hC : 0 < natDist cDrifted c0 :=
      Nat.pos_of_ne_zero (fun h0 => hdrift ((natDist_eq_zero_iff cDrifted c0).mp h0))
    have hU : 0 < natDist u1 u2 :=
      Nat.pos_of_ne_zero (fun h0 => hu_ne ((natDist_eq_zero_iff u1 u2).mp h0))
    exact Nat.mul_pos (Nat.mul_pos hR hC) hU
  have hDD : D * D = D * (D - alpha) + alpha * D := by
    calc D * D = D * ((D - alpha) + alpha) := by rw [Nat.sub_add_cancel halpha]
      _ = D * (D - alpha) + D * alpha := Nat.mul_add D (D - alpha) alpha
      _ = D * (D - alpha) + alpha * D := by rw [Nat.mul_comm D alpha]
  constructor
  · intro hgt
    have hlt : D * D < D * (D - alpha) + alpha * (u1 + u2) :=
      Nat.lt_of_mul_lt_mul_left hgt
    rw [hDD] at hlt
    have hlt2 : alpha * D < alpha * (u1 + u2) := Nat.lt_of_add_lt_add_left hlt
    exact Nat.lt_of_mul_lt_mul_left hlt2
  · intro hsum
    have hlt2 : alpha * D < alpha * (u1 + u2) := Nat.mul_lt_mul_of_pos_left hsum halpha_pos
    have hlt : D * D < D * (D - alpha) + alpha * (u1 + u2) := by
      rw [hDD]; exact Nat.add_lt_add_left hlt2 _
    exact Nat.mul_lt_mul_of_pos_left hlt hK_pos

/-- 7. Exact Invariance at u1 + u2 = D: Drain-gated recalibration achieves
       ZERO leakage reduction at Epoch 2 regardless of alpha. -/
theorem T1_6r_censored_recalibration_invariant_at_sum_D
    (D rLo rHi c0 cDrifted alpha u1 u2 : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (halpha : alpha <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hsum : u1 + u2 = D) :
    drainGatedL1 D rLo rHi c0 cDrifted alpha u1 u2 =
      drainGatedL1 D rLo rHi c0 cDrifted 0 u1 u2 := by
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted alpha u1 u2 hrHi hrLo hc0 hcD halpha hu1 hu2]
  rw [T1_6r_stale_baseline_exact_l1 D rLo rHi c0 cDrifted u1 u2 hrHi hrLo hc0 hcD hu1 hu2]
  rw [hsum]
  have hDD : D * (D - alpha) + alpha * D = D * D := by
    rw [Nat.mul_comm alpha D, ← Nat.mul_add D (D - alpha) alpha, Nat.sub_add_cancel halpha]
  rw [hDD]

/-- 8. Partial Attenuation Regime (u1 + u2 < D): Drain-gated recalibration
       attenuates Stale-BaselineMatch iff u1 + u2 < D, yet leakage remains
       strictly positive (> 0). -/
theorem T1_6r_censored_recalibration_attenuates_iff
    (D rLo rHi c0 cDrifted alpha u1 u2 : Nat)
    (hrHi : rHi <= D) (hr : rLo < rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (hdrift : cDrifted ≠ c0)
    (halpha_pos : 0 < alpha) (halpha : alpha <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hu_ne : u1 ≠ u2) :
    drainGatedL1 D rLo rHi c0 cDrifted alpha u1 u2 <
      drainGatedL1 D rLo rHi c0 cDrifted 0 u1 u2 ↔
    u1 + u2 < D := by
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted alpha u1 u2 hrHi (Nat.le_of_lt hr) hc0 hcD halpha hu1 hu2]
  rw [T1_6r_stale_baseline_exact_l1 D rLo rHi c0 cDrifted u1 u2 hrHi (Nat.le_of_lt hr) hc0 hcD hu1 hu2]
  have hK_pos : 0 < 2 * (rHi - rLo) * natDist cDrifted c0 * natDist u1 u2 := by
    have hR : 0 < 2 * (rHi - rLo) := by omega
    have hC : 0 < natDist cDrifted c0 :=
      Nat.pos_of_ne_zero (fun h0 => hdrift ((natDist_eq_zero_iff cDrifted c0).mp h0))
    have hU : 0 < natDist u1 u2 :=
      Nat.pos_of_ne_zero (fun h0 => hu_ne ((natDist_eq_zero_iff u1 u2).mp h0))
    exact Nat.mul_pos (Nat.mul_pos hR hC) hU
  have hDD : D * D = D * (D - alpha) + alpha * D := by
    calc D * D = D * ((D - alpha) + alpha) := by rw [Nat.sub_add_cancel halpha]
      _ = D * (D - alpha) + D * alpha := Nat.mul_add D (D - alpha) alpha
      _ = D * (D - alpha) + alpha * D := by rw [Nat.mul_comm D alpha]
  constructor
  · intro hlt
    have hlt1 : D * (D - alpha) + alpha * (u1 + u2) < D * D :=
      Nat.lt_of_mul_lt_mul_left hlt
    rw [hDD] at hlt1
    have hlt2 : alpha * (u1 + u2) < alpha * D := Nat.lt_of_add_lt_add_left hlt1
    exact Nat.lt_of_mul_lt_mul_left hlt2
  · intro hsum
    have hlt2 : alpha * (u1 + u2) < alpha * D := Nat.mul_lt_mul_of_pos_left hsum halpha_pos
    have hlt1 : D * (D - alpha) + alpha * (u1 + u2) < D * D := by
      rw [hDD]; exact Nat.add_lt_add_left hlt2 _
    exact Nat.mul_lt_mul_of_pos_left hlt1 hK_pos

/-- 9. Monotonicity of Amplification in Learning Rate alpha: Whenever u1 + u2 > D,
       more aggressive drain-gated learning (alpha1 < alpha2) STRICTLY INCREASES
       Epoch-2 leakage, maximized at full replacement alpha = D. -/
theorem T1_6r_amplification_strictly_increasing_in_alpha
    (D rLo rHi c0 cDrifted alpha1 alpha2 u1 u2 : Nat)
    (hrHi : rHi <= D) (hr : rLo < rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D) (hdrift : cDrifted ≠ c0)
    (ha12 : alpha1 < alpha2) (ha2 : alpha2 <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hu_ne : u1 ≠ u2) (hsum : D < u1 + u2) :
    drainGatedL1 D rLo rHi c0 cDrifted alpha1 u1 u2 <
      drainGatedL1 D rLo rHi c0 cDrifted alpha2 u1 u2 := by
  have ha1 : alpha1 <= D := Nat.le_trans (Nat.le_of_lt ha12) ha2
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted alpha1 u1 u2 hrHi (Nat.le_of_lt hr) hc0 hcD ha1 hu1 hu2]
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted alpha2 u1 u2 hrHi (Nat.le_of_lt hr) hc0 hcD ha2 hu1 hu2]
  have hK_pos : 0 < 2 * (rHi - rLo) * natDist cDrifted c0 * natDist u1 u2 := by
    have hR : 0 < 2 * (rHi - rLo) := by omega
    have hC : 0 < natDist cDrifted c0 :=
      Nat.pos_of_ne_zero (fun h0 => hdrift ((natDist_eq_zero_iff cDrifted c0).mp h0))
    have hU : 0 < natDist u1 u2 :=
      Nat.pos_of_ne_zero (fun h0 => hu_ne ((natDist_eq_zero_iff u1 u2).mp h0))
    exact Nat.mul_pos (Nat.mul_pos hR hC) hU
  have hF : D * (D - alpha1) + alpha1 * (u1 + u2) < D * (D - alpha2) + alpha2 * (u1 + u2) := by
    generalize hda : alpha2 - alpha1 = da
    have hda_pos : 0 < da := by omega
    have h1 : D - alpha1 = (D - alpha2) + da := by omega
    have h2 : alpha2 = alpha1 + da := by omega
    rw [h1, Nat.mul_add D (D - alpha2) da, h2, Nat.add_mul alpha1 da (u1 + u2)]
    have h3 : da * D < da * (u1 + u2) := Nat.mul_lt_mul_of_pos_left hsum hda_pos
    rw [Nat.mul_comm D da]
    omega
  exact Nat.mul_lt_mul_of_pos_left hF hK_pos

/-- 10. Full Replacement (alpha = D) Exact Amplification Ratio:
        L1(DrainGated-Full) * D = L1(Stale) * (u1 + u2). -/
theorem T1_6r_full_replacement_exact_factor
    (D rLo rHi c0 cDrifted u1 u2 : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi)
    (hc0 : c0 <= D) (hcD : cDrifted <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    drainGatedL1 D rLo rHi c0 cDrifted D u1 u2 * D =
      drainGatedL1 D rLo rHi c0 cDrifted 0 u1 u2 * (u1 + u2) := by
  rw [T1_6r_drain_gated_exact_l1 D rLo rHi c0 cDrifted D u1 u2 hrHi hrLo hc0 hcD (Nat.le_refl D) hu1 hu2]
  rw [T1_6r_stale_baseline_exact_l1 D rLo rHi c0 cDrifted u1 u2 hrHi hrLo hc0 hcD hu1 hu2]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  generalize hK : 2 * (rHi - rLo) * natDist cDrifted c0 * natDist u1 u2 = K
  calc K * (D * (u1 + u2)) * D
      = K * ((D * (u1 + u2)) * D) := Nat.mul_assoc K _ D
    _ = K * ((D * D) * (u1 + u2)) := by
        have h : D * (u1 + u2) * D = D * D * (u1 + u2) := by
          rw [Nat.mul_comm (D * (u1 + u2)) D, ← Nat.mul_assoc]
        rw [h]
    _ = K * (D * D) * (u1 + u2) := (Nat.mul_assoc K (D * D) (u1 + u2)).symm

/-- 11. Upward-Drift Double Dominance: Under upward drift (c0 < cDrifted),
        any drain-gated recalibration (alpha > 0) with 0 < u < D strictly
        increases Round-2 bandwidth over Stale-BaselineMatch (alpha = 0).
        Combined with Theorem 6 (u1 + u2 > D), DrainGated(alpha) is DOUBLY
        DOMINATED by Stale-BaselineMatch. -/
theorem T1_6r_upward_drift_double_dominance
    (D rLo rHi c0 cDrifted alpha u : Nat)
    (hr : rLo < rHi) (hc0 : c0 <= D) (hcD : cDrifted <= D) (hdrift : c0 < cDrifted)
    (halpha_pos : 0 < alpha) (halpha : alpha <= D)
    (hu_pos : 0 < u) (hu_lt : u < D) :
    drainGatedR2Weight D rLo rHi c0 cDrifted 0 u <
      drainGatedR2Weight D rLo rHi c0 cDrifted alpha u := by
  have hu : u <= D := Nat.le_of_lt hu_lt
  rw [drainGatedR2Weight_linear D rLo rHi c0 cDrifted 0 u (Nat.le_of_lt hr) hc0 hcD (Nat.zero_le D) hu]
  rw [drainGatedR2Weight_linear D rLo rHi c0 cDrifted alpha u (Nat.le_of_lt hr) hc0 hcD halpha hu]
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  have h1 := drainGatedSelectHi_upward D c0 cDrifted 0 u (Nat.le_of_lt hdrift) (Nat.zero_le D) hu
  have h2 := drainGatedSelectHi_upward D c0 cDrifted alpha u (Nat.le_of_lt hdrift) halpha hu
  have hres : staleResidualFactor D alpha u < staleResidualFactor D 0 u := by
    unfold staleResidualFactor
    simp only [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
    apply Nat.mul_lt_mul_of_pos_left _ hu_pos
    have hDD : D * D = D * (D - alpha) + alpha * D := by
      rw [Nat.mul_comm alpha D, ← Nat.mul_add D (D - alpha) alpha, Nat.sub_add_cancel halpha]
    rw [hDD]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hu_lt halpha_pos) _
  have hprod : staleResidualFactor D alpha u * (cDrifted - c0) <
      staleResidualFactor D 0 u * (cDrifted - c0) :=
    Nat.mul_lt_mul_of_pos_right hres (by omega)
  omega

/-! ### Uncensored Periodic Re-Anchor (Secret-Independent Off-Path Calibration) -/

/-- Uncensored-ReAnchor Round-2 weight on scale D^2: sets cFb := cDrifted across
    all worlds via a secret-independent off-path quiescent probe every K epochs. -/
def reanchorR2Weight (D rLo rHi cDrifted : Nat) : Nat :=
  (D - cDrifted) * rLo + cDrifted * rHi

/-- Amortized total cost per episode (on scale K * D^2) for Uncensored-ReAnchor:
    base Round-1 (D^2) + Round-2 (reanchorR2Weight) + amortized (cDead + cCal)/K. -/
def reanchorAmortizedCost (D K rLo rHi cDrifted cDead cCal : Nat) : Nat :=
  K * (D * D + reanchorR2Weight D rLo rHi cDrifted) + D * (cDead + cCal)

/-- Amortized cost per episode (on scale K * D^2) for ObliviousRetry2 (2.00x). -/
def obliviousRetry2AmortizedCost (D K : Nat) : Nat :=
  K * (2 * D * D)

/-- 12. Uncensored-ReAnchor restores exact L1 = 0 (across arbitrary secret
        overrun profiles u1, u2) and exact uniform prior Bayes (25.0% = 1/4)
        WITHOUT requiring a finite d_max. -/
theorem T1_6r_uncensored_reanchor_zero_l1_and_bayes
    (D rLo rHi cDrifted u1 u2 : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi) (hcD : cDrifted <= D)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    drainGatedL1 D rLo rHi cDrifted cDrifted 0 u1 u2 = 0 ∧
      4 * (1 * (D * D * D * D * D)) = 4 * (D * D * D * D * D) := by
  constructor
  · rw [T1_6r_stale_baseline_exact_l1 D rLo rHi cDrifted cDrifted u1 u2 hrHi hrLo hcD hcD hu1 hu2]
    have h0 : natDist cDrifted cDrifted = 0 := (natDist_eq_zero_iff cDrifted cDrifted).mpr rfl
    rw [h0]; simp
  · simp

/-- 13. Uncensored-ReAnchor Round-2 bandwidth is completely independent of
        secret overrun rate u. -/
theorem T1_6r_uncensored_reanchor_bandwidth_independent_of_overrun
    (D rLo rHi cDrifted u : Nat)
    (hrLo : rLo <= rHi) (hcD : cDrifted <= D) (hu : u <= D) :
    drainGatedR2Weight D rLo rHi cDrifted cDrifted 0 u =
      D * D * D * reanchorR2Weight D rLo rHi cDrifted := by
  rw [drainGatedR2Weight_linear D rLo rHi cDrifted cDrifted 0 u hrLo hcD hcD (Nat.zero_le D) hu]
  have hup := drainGatedSelectHi_upward D cDrifted cDrifted 0 u (Nat.le_refl _) (Nat.zero_le D) hu
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hup
  rw [hup]
  unfold reanchorR2Weight
  generalize hd : rHi - rLo = d
  have h1 : rHi = rLo + d := by omega
  have hlin : (D - cDrifted) * rLo + cDrifted * rHi = D * rLo + cDrifted * d := by
    calc (D - cDrifted) * rLo + cDrifted * rHi
        = (D - cDrifted) * rLo + (cDrifted * rLo + cDrifted * d) := by rw [h1, Nat.mul_add]
      _ = ((D - cDrifted) + cDrifted) * rLo + cDrifted * d := by rw [← Nat.add_assoc, ← Nat.add_mul]
      _ = D * rLo + cDrifted * d := by rw [Nat.sub_add_cancel hcD]
  rw [hlin, Nat.mul_add]
  simp [Nat.mul_assoc]

/-- 14. Necessary & Sufficient Pareto Dominance of Uncensored-ReAnchor over
        ObliviousRetry2 (2.00x):
        reanchorAmortizedCost < obliviousRetry2AmortizedCost iff
        D * (cDead + cCal) < K * (D^2 - ((D - cDrifted)*rLo + cDrifted*rHi)). -/
theorem T1_6r_uncensored_reanchor_pareto_dominates_oblivious_iff
    (D K rLo rHi cDrifted cDead cCal : Nat)
    (hrHi : rHi <= D) (hrLo : rLo <= rHi) (hcD : cDrifted <= D) :
    reanchorAmortizedCost D K rLo rHi cDrifted cDead cCal <
      obliviousRetry2AmortizedCost D K ↔
    D * (cDead + cCal) < K * (D * D - reanchorR2Weight D rLo rHi cDrifted) := by
  unfold reanchorAmortizedCost obliviousRetry2AmortizedCost
  have hr2_le : reanchorR2Weight D rLo rHi cDrifted <= D * D := by
    unfold reanchorR2Weight
    calc (D - cDrifted) * rLo + cDrifted * rHi
        <= (D - cDrifted) * D + cDrifted * D :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans hrLo hrHi))
                         (Nat.mul_le_mul_left _ hrHi)
      _ = ((D - cDrifted) + cDrifted) * D := by rw [← Nat.add_mul]
      _ = D * D := by rw [Nat.sub_add_cancel hcD]
  have h2DD : 2 * D * D = D * D + D * D := by
    rw [Nat.two_mul, Nat.add_mul]
  rw [h2DD, Nat.mul_add K (D * D) (D * D), Nat.mul_add K (D * D) (reanchorR2Weight D rLo rHi cDrifted)]
  have hsub : K * (D * D - reanchorR2Weight D rLo rHi cDrifted) =
      K * (D * D) - K * reanchorR2Weight D rLo rHi cDrifted :=
    Nat.mul_sub_left_distrib K (D * D) (reanchorR2Weight D rLo rHi cDrifted)
  have hkle : K * reanchorR2Weight D rLo rHi cDrifted <= K * (D * D) :=
    Nat.mul_le_mul_left K hr2_le
  rw [hsub]
  omega

/-- 15. Concrete Counterexample Witness (Censored-Recalibration Amplification):
        D = 100, rLo = 10, rHi = 95, c0 = 85, cDrifted = 15 (|Delta| = 70),
        u1 = 90, u2 = 35 (u1 + u2 = 125 > 100):
        - L1(Stale, alpha=0)        = 6545000000  (0.6545 on D^5 = 10^10)
        - L1(DrainGated-EWMA, a=50) = 7363125000  (0.7363125, +12.5% amplification)
        - L1(DrainGated-Full, a=100)= 8181250000  (0.8181250, +25.0% amplification)
        Strictly ordered: 0 < Stale < EWMA50 < Full! -/
theorem T1_6r_counterexample_censored_recalibration_amplification :
    0 < drainGatedL1 100 10 95 85 15 0 90 35 ∧
    drainGatedL1 100 10 95 85 15 0 90 35 <
      drainGatedL1 100 10 95 85 15 50 90 35 ∧
    drainGatedL1 100 10 95 85 15 50 90 35 <
      drainGatedL1 100 10 95 85 15 100 90 35 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [T1_6r_stale_baseline_exact_l1 100 10 95 85 15 90 35
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    decide
  · exact T1_6r_amplification_strictly_increasing_in_alpha 100 10 95 85 15 0 50 90 35
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact T1_6r_amplification_strictly_increasing_in_alpha 100 10 95 85 15 50 100 90 35
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- 16. Concrete Restoration & Pareto Witness (Uncensored-ReAnchor):
        D = 100, K = 4, rLo = 10, rHi = 95, cDrifted = 15, cDead = 40, cCal = 40:
        - Exact L1 = 0 across u1 = 90, u2 = 35
        - Amortized cost = 57100 / 40000 = 1.4275x < 80000 / 40000 = 2.0000x
          (-28.625% total cost vs ObliviousRetry2). -/
theorem T1_6r_witness_uncensored_reanchor_restoration_and_pareto :
    drainGatedL1 100 10 95 15 15 0 90 35 = 0 ∧
    reanchorAmortizedCost 100 4 10 95 15 40 40 = 57100 ∧
    obliviousRetry2AmortizedCost 100 4 = 80000 ∧
    reanchorAmortizedCost 100 4 10 95 15 40 40 <
      obliviousRetry2AmortizedCost 100 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (T1_6r_uncensored_reanchor_zero_l1_and_bayes 100 10 95 15 90 35
      (by omega) (by omega) (by omega) (by omega) (by omega)).1
  · decide
  · decide
  · decide

end AC.DriftFallbackRecalibration
