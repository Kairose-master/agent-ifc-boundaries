/-
  AC.SharedQueueCanary — Theorem T1.6o: Shared-Queue Canary-Probe Contention,
  3-Probe Majority-Vote Amplification, and Isolated-Slot / Quiescent-Drain
  Restoration (Closing RQ-C38-2).

  T1.6m and T1.6n proved that an exogenous canary probe restores exact L1 = 0
  and dominates ObliviousRetry2 when the canary outcome is strictly secret-
  independent. When the canary shares a serving queue (GPU batching / KV-cache
  queue) with live room requests, queueing contention re-couples the canary
  probe timeout rate c(s) to the active room secret s:

    1. Even when Episode 1 (ceiling q1) and Episode 2 (ceiling rLo or rHi) are
       BOTH locally T1.6k-equalized, toggling Episode 2's ceiling via a shared-
       queue canary induces exact Episode-2 L1 = 2 * (rHi - rLo) * |c(s1) - c(s2)|
       on D^2 and exact joint (L1, L2) L1 = 2 * D * (rHi - rLo) * |c(s1) - c(s2)|
       on D^3.
    2. Zero-leakage iff: L1 = 0 <-> rHi = rLo \/ c(s1) = c(s2).
    3. Under linear contention coupling c(s) = cBase + kappa * p(s), L1 scales
       strictly linearly with kappa (halving kappa halves L1) and vanishes iff
       kappa = 0 (queue isolation).
    4. Multi-probe 3-probe majority smoothing P_maj(c) = 3*D*c^2 - 2*c^3 on D^3
       STRICTLY AMPLIFIES shared-queue leakage in the interior (e.g., c1=30/100,
       c2=70/100: |c2 - c1| = 0.40 vs |P_maj(c2) - P_maj(c1)| = 0.568, +42%).
    5. Dedicated-slot isolation / quiescent queue drain enforces c(s1) = c(s2) = c0,
       restoring exact L1 = 0 and exact prior Bayes while strictly Pareto-dominating
       ObliviousRetry2 (2D) whenever amortized drain overhead cDrain / K is smaller
       than the per-episode bandwidth savings.

  Key machine-checked results (pure Lean 4 Nat arithmetic, no admitted goals, no postulated declarations):
  1.  T1_6o_ep2_mass_conservation
  2.  T1_6o_ep1_marginal_zero_l1
  3.  T1_6o_single_probe_exact_l1
  4.  T1_6o_joint_two_episode_exact_l1
  5.  T1_6o_zero_leakage_iff
  6.  T1_6o_linear_coupling_exact_l1
  7.  T1_6o_linear_coupling_zero_iff
  8.  T1_6o_half_isolation_halves_l1
  9.  T1_6o_maj3_mass_conservation
  10. T1_6o_maj3_exact_l1
  11. T1_6o_maj3_strict_amplification
  12. T1_6o_isolated_queue_zero_l1_and_bayes
  13. T1_6o_isolated_pareto_dominates_oblivious_iff
  14. T1_6o_counterexample_single_and_maj3_amplification
  15. T1_6o_witness_isolated_drain_restoration_and_pareto
-/

import AC.CanaryAmortization

namespace AC.SharedQueueCanary

open AC.GeneralProbTINI
open AC.BatchOblivious
open AC.FullCohortRetry
open AC.DecoyRetryEqualization
open AC.DriftDecoyEqualization
open AC.EstimatorFeedbackChannel
open AC.CanaryAmortization

/-! ### Part 1: Shared-Queue Single-Probe Kernel & Exact L1 Characterization -/

/-- Episode-2 Round-2 probability mass on denominator D^2 under a shared-queue
    canary with secret-dependent timeout rate c(s) <= D selecting ceiling
    rHi (on probe timeout) vs rLo (on probe success), with rLo <= rHi <= D. -/
def sqEp2R2Mass {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S) : Nat :=
  (D - c s) * rLo + c s * rHi

/-- Episode-2 marginal kernel on denominator D^2. -/
def sqEp2Kernel {S : Type} (D rLo rHi : Nat) (c : S → Nat)
    (s : S) (o : CohortOutcome) : Nat :=
  let r2 := sqEp2R2Mass D rLo rHi c s
  match o with
  | .L1 => D * D - r2
  | .L2 => r2

/-- Episode-1 marginal kernel on denominator D (locally T1.6k-equalized at q1). -/
def sqEp1Kernel {S : Type} (D q1 : Nat) (_s : S) (o : CohortOutcome) : Nat :=
  match o with
  | .L1 => D - q1
  | .L2 => q1

/-- Joint 2-episode kernel (L1, L2) on denominator D^3, where Episode 1 is
    locally T1.6k-equalized at q1 and Episode 2 uses the shared-queue canary. -/
def sqJointKernel {S : Type} (D q1 rLo rHi : Nat) (c : S → Nat)
    (s : S) (o : TwoEpObs) : Nat :=
  match o with
  | .o11 => (D - q1) * (D * D - sqEp2R2Mass D rLo rHi c s)
  | .o12 => (D - q1) * sqEp2R2Mass D rLo rHi c s
  | .o21 => q1 * (D * D - sqEp2R2Mass D rLo rHi c s)
  | .o22 => q1 * sqEp2R2Mass D rLo rHi c s

/-- Episode-2 marginal L1 divergence on denominator D^2. -/
def sqEp2L1 {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s1 s2 : S) : Nat :=
  l1Div cohortObs (sqEp2Kernel D rLo rHi c s1) (sqEp2Kernel D rLo rHi c s2)

/-- Joint 2-episode L1 divergence on denominator D^3. -/
def sqJointL1 {S : Type} (D q1 rLo rHi : Nat) (c : S → Nat) (s1 s2 : S) : Nat :=
  l1Div twoEpObs (sqJointKernel D q1 rLo rHi c s1) (sqJointKernel D q1 rLo rHi c s2)

private theorem sqEp2R2Mass_eq {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S)
    (hc : c s ≤ D) (hr : rLo ≤ rHi) :
    sqEp2R2Mass D rLo rHi c s = D * rLo + c s * (rHi - rLo) := by
  unfold sqEp2R2Mass
  have h1 : (D - c s) * rLo + c s * rLo = D * rLo := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hc]
  have h2 : c s * rHi = c s * rLo + c s * (rHi - rLo) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
  omega

private theorem sqEp2R2Mass_le {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S)
    (hc : c s ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    sqEp2R2Mass D rLo rHi c s ≤ D * D := by
  unfold sqEp2R2Mass
  have h1 : (D - c s) * rLo ≤ (D - c s) * D := Nat.mul_le_mul_left _ (Nat.le_trans hrLo hrHi)
  have h2 : c s * rHi ≤ c s * D := Nat.mul_le_mul_left _ hrHi
  have h3 : (D - c s) * D + c s * D = D * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hc]
  omega

private theorem natDist_two_outcome (M a b : Nat) (ha : a ≤ M) (hb : b ≤ M) :
    natDist (M - a) (M - b) + natDist a b = 2 * natDist a b := by
  unfold natDist
  omega

private theorem natDist_add_left (k a b : Nat) :
    natDist (k + a) (k + b) = natDist a b := by
  unfold natDist
  omega

private theorem natDist_mul_right (a b k : Nat) :
    natDist (a * k) (b * k) = natDist a b * k := by
  unfold natDist
  by_cases h : a ≤ b
  · have hm : a * k ≤ b * k := Nat.mul_le_mul_right k h
    have h1 : a * k - b * k = 0 := Nat.sub_eq_zero_of_le hm
    have h2 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, h2, Nat.zero_add, Nat.zero_add, Nat.sub_mul]
  · have h' : b ≤ a := Nat.le_of_not_le h
    have hm : b * k ≤ a * k := Nat.mul_le_mul_right k h'
    have h1 : b * k - a * k = 0 := Nat.sub_eq_zero_of_le hm
    have h2 : b - a = 0 := Nat.sub_eq_zero_of_le h'
    rw [h1, h2, Nat.add_zero, Nat.add_zero, Nat.sub_mul]

private theorem natDist_mul_left (k a b : Nat) :
    natDist (k * a) (k * b) = k * natDist a b := by
  rw [Nat.mul_comm k a, Nat.mul_comm k b, natDist_mul_right, Nat.mul_comm]

/-- Theorem 1 (Mass Conservation): Episode-2 shared-queue kernel sums to D^2. -/
theorem T1_6o_ep2_mass_conservation
    {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S)
    (hc : c s ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    (cohortObs.map (sqEp2Kernel D rLo rHi c s)).sum = D * D := by
  have hle := sqEp2R2Mass_le D rLo rHi c s hc hrLo hrHi
  simp only [cohortObs, List.map, List.sum_cons, List.sum_nil, sqEp2Kernel]
  omega

/-- Theorem 2 (Episode-1 Marginal Zero Leakage): Locally T1.6k-equalized
    Episode 1 has zero marginal L1 divergence between any two secrets. -/
theorem T1_6o_ep1_marginal_zero_l1
    {S : Type} (D q1 : Nat) (s1 s2 : S) :
    l1Div cohortObs (sqEp1Kernel D q1 s1) (sqEp1Kernel D q1 s2) = 0 := by
  simp only [l1Div, cohortObs, sumList, List.foldr, sqEp1Kernel, natDist]
  omega

/-- Theorem 3 (Exact Single-Probe Shared-Queue L1): Even when Episode 2 is
    locally T1.6k-equalized at rLo or rHi, a shared-queue canary with timeout
    rate c(s) induces exact L1 = 2 * (rHi - rLo) * natDist (c s1) (c s2) on D^2. -/
theorem T1_6o_single_probe_exact_l1
    {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s1 s2 : S)
    (hc1 : c s1 ≤ D) (hc2 : c s2 ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    sqEp2L1 D rLo rHi c s1 s2 = 2 * (rHi - rLo) * natDist (c s1) (c s2) := by
  have hle1 := sqEp2R2Mass_le D rLo rHi c s1 hc1 hrLo hrHi
  have hle2 := sqEp2R2Mass_le D rLo rHi c s2 hc2 hrLo hrHi
  have heq1 := sqEp2R2Mass_eq D rLo rHi c s1 hc1 hrLo
  have heq2 := sqEp2R2Mass_eq D rLo rHi c s2 hc2 hrLo
  unfold sqEp2L1 l1Div
  simp only [cohortObs, sumList, List.foldr, Nat.add_zero, sqEp2Kernel]
  rw [natDist_two_outcome (D * D) _ _ hle1 hle2, heq1, heq2,
      natDist_add_left, natDist_mul_right]
  rw [Nat.mul_assoc, Nat.mul_comm (natDist (c s1) (c s2)) (rHi - rLo), ← Nat.mul_assoc]

/-- Theorem 4 (Exact Joint 2-Episode L1): Joint (L1, L2) L1 divergence on D^3
    equals 2 * D * (rHi - rLo) * natDist (c s1) (c s2). -/
theorem T1_6o_joint_two_episode_exact_l1
    {S : Type} (D q1 rLo rHi : Nat) (c : S → Nat) (s1 s2 : S)
    (hq1 : q1 ≤ D) (hc1 : c s1 ≤ D) (hc2 : c s2 ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    sqJointL1 D q1 rLo rHi c s1 s2 = 2 * D * (rHi - rLo) * natDist (c s1) (c s2) := by
  have hle1 := sqEp2R2Mass_le D rLo rHi c s1 hc1 hrLo hrHi
  have hle2 := sqEp2R2Mass_le D rLo rHi c s2 hc2 hrLo hrHi
  have heq1 := sqEp2R2Mass_eq D rLo rHi c s1 hc1 hrLo
  have heq2 := sqEp2R2Mass_eq D rLo rHi c s2 hc2 hrLo
  unfold sqJointL1 l1Div
  simp only [twoEpObs, sumList, List.foldr, Nat.add_zero, sqJointKernel]
  rw [natDist_mul_left (D - q1), natDist_mul_left (D - q1),
      natDist_mul_left q1, natDist_mul_left q1]
  have htwo := natDist_two_outcome (D * D) (sqEp2R2Mass D rLo rHi c s1)
    (sqEp2R2Mass D rLo rHi c s2) hle1 hle2
  have hdist : natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2) =
      (rHi - rLo) * natDist (c s1) (c s2) := by
    rw [heq1, heq2, natDist_add_left, natDist_mul_right, Nat.mul_comm]
  have hsum : (D - q1) * natDist (D * D - sqEp2R2Mass D rLo rHi c s1)
                (D * D - sqEp2R2Mass D rLo rHi c s2) +
              (D - q1) * natDist (sqEp2R2Mass D rLo rHi c s1)
                (sqEp2R2Mass D rLo rHi c s2) =
              (D - q1) * (2 * natDist (sqEp2R2Mass D rLo rHi c s1)
                (sqEp2R2Mass D rLo rHi c s2)) := by
    rw [← Nat.mul_add, htwo]
  have hsum2 : q1 * natDist (D * D - sqEp2R2Mass D rLo rHi c s1)
                 (D * D - sqEp2R2Mass D rLo rHi c s2) +
               q1 * natDist (sqEp2R2Mass D rLo rHi c s1)
                 (sqEp2R2Mass D rLo rHi c s2) =
               q1 * (2 * natDist (sqEp2R2Mass D rLo rHi c s1)
                 (sqEp2R2Mass D rLo rHi c s2)) := by
    rw [← Nat.mul_add, htwo]
  have hcombine :
      (D - q1) * (2 * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2)) +
      q1 * (2 * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2)) =
      D * (2 * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2)) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hq1]
  calc
    (D - q1) * natDist (D * D - sqEp2R2Mass D rLo rHi c s1) (D * D - sqEp2R2Mass D rLo rHi c s2) +
      ((D - q1) * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2) +
      (q1 * natDist (D * D - sqEp2R2Mass D rLo rHi c s1) (D * D - sqEp2R2Mass D rLo rHi c s2) +
      q1 * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2)))
        = ((D - q1) * natDist (D * D - sqEp2R2Mass D rLo rHi c s1) (D * D - sqEp2R2Mass D rLo rHi c s2) +
           (D - q1) * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2)) +
          (q1 * natDist (D * D - sqEp2R2Mass D rLo rHi c s1) (D * D - sqEp2R2Mass D rLo rHi c s2) +
           q1 * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2)) := by omega
    _ = D * (2 * natDist (sqEp2R2Mass D rLo rHi c s1) (sqEp2R2Mass D rLo rHi c s2)) := by
          rw [hsum, hsum2, hcombine]
    _ = D * (2 * ((rHi - rLo) * natDist (c s1) (c s2))) := by rw [hdist]
    _ = 2 * D * (rHi - rLo) * natDist (c s1) (c s2) := by
          rw [Nat.mul_left_comm D 2, Nat.mul_assoc, Nat.mul_assoc]

/-- Theorem 5 (Necessary & Sufficient Zero-Leakage Iff): Shared-queue Episode-2
    L1 vanishes iff the ceiling is non-adaptive (rHi = rLo) or the canary rate is
    secret-independent (c s1 = c s2). -/
theorem T1_6o_zero_leakage_iff
    {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s1 s2 : S)
    (hc1 : c s1 ≤ D) (hc2 : c s2 ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    sqEp2L1 D rLo rHi c s1 s2 = 0 ↔ rHi = rLo ∨ c s1 = c s2 := by
  rw [T1_6o_single_probe_exact_l1 D rLo rHi c s1 s2 hc1 hc2 hrLo hrHi]
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h1 | h2
    · rcases Nat.mul_eq_zero.mp h1 with h20 | hdiff
      · omega
      · left; omega
    · right; unfold natDist at h2; omega
  · intro h
    rcases h with rfl | hc
    · simp
    · rw [hc]; unfold natDist; simp

/-! ### Part 2: Linear Contention Coupling Specialization -/

/-- Linear shared-queue contention model: canary timeout rate is affine in the
    active room's secret-dependent load p(s) with coupling strength kappa. -/
def linearContention {S : Type} (cBase kappa : Nat) (p : S → Nat) (s : S) : Nat :=
  cBase + kappa * p s

/-- Theorem 6 (Linear Coupling Exact L1): Under linear queue contention
    c(s) = cBase + kappa * p(s), Episode-2 L1 equals
    2 * (rHi - rLo) * kappa * natDist (p s1) (p s2). -/
theorem T1_6o_linear_coupling_exact_l1
    {S : Type} (D rLo rHi cBase kappa : Nat) (p : S → Nat) (s1 s2 : S)
    (hc1 : linearContention cBase kappa p s1 ≤ D)
    (hc2 : linearContention cBase kappa p s2 ≤ D)
    (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    sqEp2L1 D rLo rHi (linearContention cBase kappa p) s1 s2 =
      2 * (rHi - rLo) * kappa * natDist (p s1) (p s2) := by
  rw [T1_6o_single_probe_exact_l1 D rLo rHi (linearContention cBase kappa p) s1 s2 hc1 hc2 hrLo hrHi]
  unfold linearContention
  rw [natDist_add_left, natDist_mul_left, ← Nat.mul_assoc]

/-- Theorem 7 (Linear Coupling Zero-Leakage Iff): When rLo < rHi and
    p s1 != p s2, linear-contention L1 vanishes iff kappa = 0 (queue isolation). -/
theorem T1_6o_linear_coupling_zero_iff
    {S : Type} (D rLo rHi cBase kappa : Nat) (p : S → Nat) (s1 s2 : S)
    (hc1 : linearContention cBase kappa p s1 ≤ D)
    (hc2 : linearContention cBase kappa p s2 ≤ D)
    (hrLt : rLo < rHi) (hrHi : rHi ≤ D) (hpNe : p s1 ≠ p s2) :
    sqEp2L1 D rLo rHi (linearContention cBase kappa p) s1 s2 = 0 ↔ kappa = 0 := by
  rw [T1_6o_linear_coupling_exact_l1 D rLo rHi cBase kappa p s1 s2 hc1 hc2 (Nat.le_of_lt hrLt) hrHi]
  have hdiff : rHi - rLo ≠ 0 := by omega
  have hpdist : natDist (p s1) (p s2) ≠ 0 := by
    unfold natDist
    omega
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h1 | h2
    · rcases Nat.mul_eq_zero.mp h1 with h20 | hk
      · rcases Nat.mul_eq_zero.mp h20 with htwo | hr0
        · omega
        · exact absurd hr0 hdiff
      · exact hk
    · exact absurd h2 hpdist
  · intro hk
    rw [hk]
    simp

/-- Theorem 8 (Half-Isolation Exact Attenuation): Halving contention coupling
    (kappa vs 2 * kappa) reduces Episode-2 L1 by an exact factor of 2. -/
theorem T1_6o_half_isolation_halves_l1
    {S : Type} (D rLo rHi cBase kappa : Nat) (p : S → Nat) (s1 s2 : S)
    (hc1Full : linearContention cBase (2 * kappa) p s1 ≤ D)
    (hc2Full : linearContention cBase (2 * kappa) p s2 ≤ D)
    (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    sqEp2L1 D rLo rHi (linearContention cBase (2 * kappa) p) s1 s2 =
      2 * sqEp2L1 D rLo rHi (linearContention cBase kappa p) s1 s2 := by
  have hc1Half : linearContention cBase kappa p s1 ≤ D := by
    unfold linearContention at hc1Full ⊢
    have : kappa * p s1 ≤ 2 * kappa * p s1 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hc2Half : linearContention cBase kappa p s2 ≤ D := by
    unfold linearContention at hc2Full ⊢
    have : kappa * p s2 ≤ 2 * kappa * p s2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [T1_6o_linear_coupling_exact_l1 D rLo rHi cBase (2 * kappa) p s1 s2 hc1Full hc2Full hrLo hrHi,
      T1_6o_linear_coupling_exact_l1 D rLo rHi cBase kappa p s1 s2 hc1Half hc2Half hrLo hrHi]
  have h1 : 2 * (rHi - rLo) * (2 * kappa) = 2 * (2 * (rHi - rLo) * kappa) := by
    rw [Nat.mul_left_comm (2 * (rHi - rLo)) 2 kappa, Nat.mul_assoc]
  rw [h1, Nat.mul_assoc]

/-! ### Part 3: 3-Probe Majority-Vote Amplification -/

/-- Numerator of 3-probe majority-vote timeout probability on denominator D^3:
    P_maj(c/D) = (3*c^2*(D-c) + c^3) / D^3 = (3*D*c^2 - 2*c^3) / D^3. -/
def maj3Num (D c : Nat) : Nat :=
  3 * c * c * (D - c) + c * c * c

/-- Helper: binomial cube identity (a + c)^3 = a^3 + 3 a^2 c + 3 c^2 a + c^3. -/
private theorem cube_add_expand (a c : Nat) :
    (a + c) * (a + c) * (a + c) =
      a * a * a + 3 * a * a * c + 3 * c * c * a + c * c * c := by
  have hmul : (a + c) * (a + c) = a * a + a * c + c * a + c * c := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  calc
    (a + c) * (a + c) * (a + c)
        = (a * a + 2 * a * c + c * c) * (a + c) := by
            have hca : a * c = c * a := Nat.mul_comm a c
            have h2ac : 2 * a * c = a * c + a * c := by
              rw [Nat.two_mul, Nat.add_mul]
            have heq : a * a + a * c + c * a + c * c = a * a + 2 * a * c + c * c := by
              omega
            rw [hmul, heq]
    _ = (a * a + 2 * a * c + c * c) * a + (a * a + 2 * a * c + c * c) * c :=
          Nat.mul_add _ a c
    _ = (a * a * a + 2 * a * c * a + c * c * a) + (a * a * c + 2 * a * c * c + c * c * c) := by
          simp only [Nat.add_mul]
    _ = a * a * a + 3 * a * a * c + 3 * c * c * a + c * c * c := by
          have e1 : 2 * a * c * a = 2 * (a * a * c) := by
            calc 2 * a * c * a = 2 * a * (c * a) := Nat.mul_assoc _ c a
              _ = 2 * a * (a * c) := by rw [Nat.mul_comm c a]
              _ = 2 * (a * (a * c)) := Nat.mul_assoc 2 a (a * c)
              _ = 2 * (a * a * c) := by rw [Nat.mul_assoc a a c]
          have e2 : 2 * a * c * c = 2 * (c * c * a) := by
            calc 2 * a * c * c = 2 * (a * c * c) := by
                  rw [Nat.mul_assoc 2 a c, Nat.mul_assoc 2 (a * c) c]
              _ = 2 * (c * c * a) := by
                  have : a * c * c = c * c * a := by
                    rw [Nat.mul_assoc a c c, Nat.mul_comm a (c * c)]
                  rw [this]
          have e3 : 3 * a * a * c = 2 * (a * a * c) + a * a * c := by
            have : 3 * a * a * c = 3 * (a * a * c) := by
              rw [Nat.mul_assoc 3 a a, Nat.mul_assoc 3 (a * a) c]
            rw [this]
            omega
          have e4 : 3 * c * c * a = 2 * (c * c * a) + c * c * a := by
            have : 3 * c * c * a = 3 * (c * c * a) := by
              rw [Nat.mul_assoc 3 c c, Nat.mul_assoc 3 (c * c) a]
            rw [this]
            omega
          omega

/-- Helper: binomial expansion showing maj3Num D c <= D^3 for all c <= D. -/
private theorem maj3Num_le_cube (D c : Nat) (hc : c ≤ D) :
    maj3Num D c ≤ D * D * D := by
  unfold maj3Num
  have hsplit : D = (D - c) + c := (Nat.sub_add_cancel hc).symm
  have hexp := cube_add_expand (D - c) c
  rw [← hsplit] at hexp
  omega

/-- Episode-2 Round-2 probability mass on denominator D^4 under 3-probe majority
    vote on a shared queue. -/
def maj3Ep2R2Mass {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S) : Nat :=
  (D * D * D - maj3Num D (c s)) * rLo + maj3Num D (c s) * rHi

/-- Episode-2 marginal kernel on denominator D^4 under 3-probe majority vote. -/
def maj3Ep2Kernel {S : Type} (D rLo rHi : Nat) (c : S → Nat)
    (s : S) (o : CohortOutcome) : Nat :=
  let r2 := maj3Ep2R2Mass D rLo rHi c s
  match o with
  | .L1 => D * D * D * D - r2
  | .L2 => r2

/-- Episode-2 L1 divergence on denominator D^4 under 3-probe majority vote. -/
def maj3Ep2L1 {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s1 s2 : S) : Nat :=
  l1Div cohortObs (maj3Ep2Kernel D rLo rHi c s1) (maj3Ep2Kernel D rLo rHi c s2)

private theorem maj3Ep2R2Mass_eq {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S)
    (hc : c s ≤ D) (hr : rLo ≤ rHi) :
    maj3Ep2R2Mass D rLo rHi c s = D * D * D * rLo + maj3Num D (c s) * (rHi - rLo) := by
  unfold maj3Ep2R2Mass
  have hm := maj3Num_le_cube D (c s) hc
  have h1 : (D * D * D - maj3Num D (c s)) * rLo + maj3Num D (c s) * rLo = D * D * D * rLo := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hm]
  have h2 : maj3Num D (c s) * rHi = maj3Num D (c s) * rLo + maj3Num D (c s) * (rHi - rLo) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
  omega

private theorem maj3Ep2R2Mass_le {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S)
    (hc : c s ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    maj3Ep2R2Mass D rLo rHi c s ≤ D * D * D * D := by
  unfold maj3Ep2R2Mass
  have hm := maj3Num_le_cube D (c s) hc
  have h1 : (D * D * D - maj3Num D (c s)) * rLo ≤ (D * D * D - maj3Num D (c s)) * D :=
    Nat.mul_le_mul_left _ (Nat.le_trans hrLo hrHi)
  have h2 : maj3Num D (c s) * rHi ≤ maj3Num D (c s) * D := Nat.mul_le_mul_left _ hrHi
  have h3 : (D * D * D - maj3Num D (c s)) * D + maj3Num D (c s) * D = D * D * D * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hm]
  omega

/-- Theorem 9 (3-Probe Majority Mass Conservation): maj3Ep2Kernel sums to D^4. -/
theorem T1_6o_maj3_mass_conservation
    {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s : S)
    (hc : c s ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    (cohortObs.map (maj3Ep2Kernel D rLo rHi c s)).sum = D * D * D * D := by
  have hle := maj3Ep2R2Mass_le D rLo rHi c s hc hrLo hrHi
  simp only [cohortObs, List.map, List.sum_cons, List.sum_nil, maj3Ep2Kernel]
  omega

/-- Theorem 10 (Exact 3-Probe Majority L1): Episode-2 L1 under 3-probe majority
    on denominator D^4 equals 2 * (rHi - rLo) * natDist (maj3Num D (c s1)) (maj3Num D (c s2)). -/
theorem T1_6o_maj3_exact_l1
    {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s1 s2 : S)
    (hc1 : c s1 ≤ D) (hc2 : c s2 ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    maj3Ep2L1 D rLo rHi c s1 s2 =
      2 * (rHi - rLo) * natDist (maj3Num D (c s1)) (maj3Num D (c s2)) := by
  have hle1 := maj3Ep2R2Mass_le D rLo rHi c s1 hc1 hrLo hrHi
  have hle2 := maj3Ep2R2Mass_le D rLo rHi c s2 hc2 hrLo hrHi
  have heq1 := maj3Ep2R2Mass_eq D rLo rHi c s1 hc1 hrLo
  have heq2 := maj3Ep2R2Mass_eq D rLo rHi c s2 hc2 hrLo
  unfold maj3Ep2L1 l1Div
  simp only [cohortObs, sumList, List.foldr, Nat.add_zero, maj3Ep2Kernel]
  rw [natDist_two_outcome (D * D * D * D) _ _ hle1 hle2, heq1, heq2,
      natDist_add_left, natDist_mul_right]
  rw [Nat.mul_assoc, Nat.mul_comm (natDist _ _) (rHi - rLo), ← Nat.mul_assoc]

/-- Helper identity: maj3Num D c + 2 * c^3 = 3 * D * c^2 for c <= D. -/
private theorem maj3Num_add_two_cube (D c : Nat) (hc : c ≤ D) :
    maj3Num D c + 2 * (c * c * c) = 3 * D * (c * c) := by
  unfold maj3Num
  have hsub : 3 * c * c * (D - c) + 3 * c * c * c = 3 * c * c * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hc]
  have hcomm : 3 * c * c * D = 3 * D * (c * c) := by
    calc 3 * c * c * D = 3 * (c * c) * D := by rw [Nat.mul_assoc 3 c c]
      _ = 3 * ((c * c) * D) := Nat.mul_assoc 3 (c * c) D
      _ = 3 * (D * (c * c)) := by rw [Nat.mul_comm (c * c) D]
      _ = 3 * D * (c * c) := (Nat.mul_assoc 3 D (c * c)).symm
  have h3 : 3 * c * c * c = 3 * (c * c * c) := by
    rw [Nat.mul_assoc 3 c c, Nat.mul_assoc 3 (c * c) c]
  omega

/-- Helper: strict amplification on the underlying Nat rates c1 < c2 <= D. -/
private theorem maj3_gap_strict_amp (D c1 c2 : Nat)
    (hc1 : c1 ≤ D) (hc2 : c2 ≤ D) (hlt : c1 < c2)
    (hint : D * D + 2 * (c1 * c1 + c1 * c2 + c2 * c2) < 3 * D * (c1 + c2)) :
    D * D * natDist c1 c2 < natDist (maj3Num D c1) (maj3Num D c2) := by
  have hposGap : 0 < c2 - c1 := by omega
  have hId1 := maj3Num_add_two_cube D c1 hc1
  have hId2 := maj3Num_add_two_cube D c2 hc2
  have hsq : (c2 - c1) * (c1 + c2) + c1 * c1 = c2 * c2 := by
    have h1 : (c2 - c1) * (c1 + c2) = (c2 - c1) * c1 + (c2 - c1) * c2 := Nat.mul_add _ c1 c2
    have h2 : (c2 - c1) * c1 + c1 * c1 = c2 * c1 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    have h3 : (c2 - c1) * c2 + c1 * c2 = c2 * c2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    have h4 : c2 * c1 = c1 * c2 := Nat.mul_comm c2 c1
    omega
  have hcu : (c2 - c1) * (c1 * c1 + c1 * c2 + c2 * c2) + c1 * c1 * c1 = c2 * c2 * c2 := by
    have h1 : (c2 - c1) * (c1 * c1 + c1 * c2 + c2 * c2) =
        (c2 - c1) * (c1 * c1) + (c2 - c1) * (c1 * c2) + (c2 - c1) * (c2 * c2) := by
      simp only [Nat.mul_add]
    have h2 : (c2 - c1) * (c1 * c1) + c1 * c1 * c1 = c2 * (c1 * c1) := by
      rw [Nat.mul_assoc c1 c1 c1, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    have h3 : (c2 - c1) * (c1 * c2) + c1 * (c1 * c2) = c2 * (c1 * c2) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    have h4 : (c2 - c1) * (c2 * c2) + c1 * (c2 * c2) = c2 * (c2 * c2) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    have e1 : c2 * (c1 * c1) = c1 * (c1 * c2) := by
      rw [← Nat.mul_assoc c2 c1 c1, Nat.mul_comm c2 c1, Nat.mul_assoc c1 c2 c1,
          Nat.mul_comm c2 c1]
    have e2 : c2 * (c1 * c2) = c1 * (c2 * c2) := by
      rw [Nat.mul_left_comm c2 c1 c2]
    have e3 : c2 * (c2 * c2) = c2 * c2 * c2 := (Nat.mul_assoc c2 c2 c2).symm
    omega
  have hmulInt :
      (c2 - c1) * (D * D + 2 * (c1 * c1 + c1 * c2 + c2 * c2)) <
      (c2 - c1) * (3 * D * (c1 + c2)) :=
    Nat.mul_lt_mul_of_pos_left hint hposGap
  have hRhs : (c2 - c1) * (3 * D * (c1 + c2)) + 3 * D * (c1 * c1) = 3 * D * (c2 * c2) := by
    have : (c2 - c1) * (3 * D * (c1 + c2)) = 3 * D * ((c2 - c1) * (c1 + c2)) := by
      rw [Nat.mul_left_comm (c2 - c1) (3 * D) (c1 + c2)]
    rw [this, ← Nat.mul_add, hsq]
  have hLhs : (c2 - c1) * (2 * (c1 * c1 + c1 * c2 + c2 * c2)) + 2 * (c1 * c1 * c1) =
      2 * (c2 * c2 * c2) := by
    have : (c2 - c1) * (2 * (c1 * c1 + c1 * c2 + c2 * c2)) =
        2 * ((c2 - c1) * (c1 * c1 + c1 * c2 + c2 * c2)) := by
      rw [Nat.mul_left_comm]
    rw [this, ← Nat.mul_add, hcu]
  have hMajGap : D * D * (c2 - c1) + maj3Num D c1 < maj3Num D c2 := by
    have hdistL : (c2 - c1) * (D * D + 2 * (c1 * c1 + c1 * c2 + c2 * c2)) =
        (c2 - c1) * (D * D) + (c2 - c1) * (2 * (c1 * c1 + c1 * c2 + c2 * c2)) :=
      Nat.mul_add _ _ _
    have hcomm : (c2 - c1) * (D * D) = D * D * (c2 - c1) := Nat.mul_comm _ _
    omega
  have hdistSingle : natDist c1 c2 = c2 - c1 := by
    unfold natDist
    omega
  have hdistMaj : natDist (maj3Num D c1) (maj3Num D c2) = maj3Num D c2 - maj3Num D c1 := by
    unfold natDist
    omega
  rw [hdistSingle, hdistMaj]
  omega

/-- Theorem 11 (General Interior 3-Probe Majority Amplification):
    Whenever c1 < c2 <= D, rLo < rHi <= D, and the interior condition
    3 * D * (c1 + c2) > D * D + 2 * (c1 * c1 + c1 * c2 + c2 * c2) holds,
    3-probe majority vote on a shared queue STRICTLY AMPLIFIES Episode-2 L1
    compared to single-probe (both scaled to common denominator D^4). -/
theorem T1_6o_maj3_strict_amplification
    {S : Type} (D rLo rHi : Nat) (c : S → Nat) (s1 s2 : S)
    (hc1 : c s1 ≤ D) (hc2 : c s2 ≤ D) (hlt : c s1 < c s2)
    (hrLt : rLo < rHi) (hrHi : rHi ≤ D)
    (hint : D * D + 2 * (c s1 * c s1 + c s1 * c s2 + c s2 * c s2) < 3 * D * (c s1 + c s2)) :
    D * D * sqEp2L1 D rLo rHi c s1 s2 < maj3Ep2L1 D rLo rHi c s1 s2 := by
  have hrLo : rLo ≤ rHi := Nat.le_of_lt hrLt
  rw [T1_6o_single_probe_exact_l1 D rLo rHi c s1 s2 hc1 hc2 hrLo hrHi,
      T1_6o_maj3_exact_l1 D rLo rHi c s1 s2 hc1 hc2 hrLo hrHi]
  have hposFactor : 0 < 2 * (rHi - rLo) := by omega
  have hltDist := maj3_gap_strict_amp D (c s1) (c s2) hc1 hc2 hlt hint
  have hscaled : 2 * (rHi - rLo) * (D * D * natDist (c s1) (c s2)) <
      2 * (rHi - rLo) * natDist (maj3Num D (c s1)) (maj3Num D (c s2)) :=
    Nat.mul_lt_mul_of_pos_left hltDist hposFactor
  have hlhsEq : D * D * (2 * (rHi - rLo) * natDist (c s1) (c s2)) =
      2 * (rHi - rLo) * (D * D * natDist (c s1) (c s2)) := by
    rw [Nat.mul_left_comm (D * D) (2 * (rHi - rLo)) (natDist (c s1) (c s2))]
  rw [hlhsEq]
  exact hscaled

/-! ### Part 4: Isolated-Slot / Quiescent-Drain Restoration & Pareto Dominance -/

private theorem nat_max_mul_right (a b k : Nat) :
    (a * k).max (b * k) = a.max b * k := by
  by_cases h : a ≤ b
  · have hm : a * k ≤ b * k := Nat.mul_le_mul_right k h
    simp only [Nat.max_def, h, hm, ↓reduceIte]
  · have h' : b ≤ a := Nat.le_of_not_le h
    have hm : b * k ≤ a * k := Nat.mul_le_mul_right k h'
    simp only [Nat.max_def, h, ↓reduceIte]
    split <;> omega

private theorem maxList_mul_const_sq {S : Type} (xs : List S) (f : S → Nat) (k : Nat) :
    maxList xs (fun s => f s * k) = maxList xs f * k := by
  induction xs with
  | nil => simp [maxList]
  | cons x rest ih =>
    simp only [maxList, List.foldr] at ih ⊢
    rw [ih, nat_max_mul_right]

/-- Theorem 12 (Isolated-Slot / Quiescent-Drain Restoration):
    When dedicated-slot isolation or quiescent queue drain enforces a secret-
    independent canary timeout rate c(s) = c0 for all s, Episode-2 L1 = 0,
    joint 2-episode L1 = 0, and exact prior Bayes accuracy (maxPrior * D^2)
    is restored on Episode 2. -/
theorem T1_6o_isolated_queue_zero_l1_and_bayes
    {S : Type} (D q1 rLo rHi c0 : Nat) (secrets : List S) (prior : S → Nat)
    (hq1 : q1 ≤ D) (hc0 : c0 ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    (∀ s1 s2 : S, sqEp2L1 D rLo rHi (fun _ => c0) s1 s2 = 0) ∧
    (∀ s1 s2 : S, sqJointL1 D q1 rLo rHi (fun _ => c0) s1 s2 = 0) ∧
    bayesSuccessMass secrets cohortObs prior (sqEp2Kernel D rLo rHi (fun _ => c0)) =
      maxList secrets prior * (D * D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 s2
    rw [T1_6o_single_probe_exact_l1 D rLo rHi (fun _ => c0) s1 s2 hc0 hc0 hrLo hrHi]
    unfold natDist; simp
  · intro s1 s2
    rw [T1_6o_joint_two_episode_exact_l1 D q1 rLo rHi (fun _ => c0) s1 s2 hq1 hc0 hc0 hrLo hrHi]
    unfold natDist; simp
  · have hle : (D - c0) * rLo + c0 * rHi ≤ D * D := by
      have h1 : (D - c0) * rLo ≤ (D - c0) * D := Nat.mul_le_mul_left _ (Nat.le_trans hrLo hrHi)
      have h2 : c0 * rHi ≤ c0 * D := Nat.mul_le_mul_left _ hrHi
      have h3 : (D - c0) * D + c0 * D = D * D := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hc0]
      omega
    unfold bayesSuccessMass
    simp only [cohortObs, sumList, List.foldr, Nat.add_zero, sqEp2Kernel, sqEp2R2Mass]
    rw [maxList_mul_const_sq secrets prior (D * D - ((D - c0) * rLo + c0 * rHi)),
        maxList_mul_const_sq secrets prior ((D - c0) * rLo + c0 * rHi),
        ← Nat.mul_add, Nat.sub_add_cancel hle]

/-- Amortized K-episode total cost (bandwidth + drain/isolation overhead) on
    common scale D^2 per episode (so 1 round = D^2, ObliviousRetry2 = 2*D^2):
    per-episode bandwidth = D^2 + ((D - c0) * rLo + c0 * rHi), plus once-per-
    epoch drain/isolation overhead D * cDrain. -/
def isolatedTotalCostK (D rLo rHi c0 K cDrain : Nat) : Nat :=
  K * (D * D + ((D - c0) * rLo + c0 * rHi)) + D * cDrain

/-- ObliviousRetry2 total cost over K episodes on common scale D^2 per episode. -/
def obliviousTotalCostK (D K : Nat) : Nat :=
  K * (2 * D * D)

/-- Theorem 13 (Closed-Form Pareto Dominance over ObliviousRetry2):
    Isolated-slot / quiescent-drain canary strictly dominates ObliviousRetry2
    in K-episode total amortized cost iff the epoch drain overhead D * cDrain
    is strictly smaller than the K-episode bandwidth savings
    K * (D^2 - ((D - c0) * rLo + c0 * rHi)). -/
theorem T1_6o_isolated_pareto_dominates_oblivious_iff
    (D rLo rHi c0 K cDrain : Nat)
    (hc0 : c0 ≤ D) (hrLo : rLo ≤ rHi) (hrHi : rHi ≤ D) :
    isolatedTotalCostK D rLo rHi c0 K cDrain < obliviousTotalCostK D K ↔
      D * cDrain < K * (D * D - ((D - c0) * rLo + c0 * rHi)) := by
  have hle : (D - c0) * rLo + c0 * rHi ≤ D * D := by
    have h1 : (D - c0) * rLo ≤ (D - c0) * D := Nat.mul_le_mul_left _ (Nat.le_trans hrLo hrHi)
    have h2 : c0 * rHi ≤ c0 * D := Nat.mul_le_mul_left _ hrHi
    have h3 : (D - c0) * D + c0 * D = D * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hc0]
    omega
  unfold isolatedTotalCostK obliviousTotalCostK
  have hsplit : K * (2 * D * D) =
      K * (D * D + ((D - c0) * rLo + c0 * rHi)) +
      K * (D * D - ((D - c0) * rLo + c0 * rHi)) := by
    rw [← Nat.mul_add]
    have h2D : 2 * D * D = D * D + D * D := by rw [Nat.two_mul, Nat.add_mul]
    have : D * D + ((D - c0) * rLo + c0 * rHi) + (D * D - ((D - c0) * rLo + c0 * rHi)) =
        2 * D * D := by omega
    rw [this]
  omega

/-! ### Part 5: Concrete Witnesses & Amplification Counterexample -/

/-- Concrete shared-queue canary timeout rates on D = 100:
    high-contention secrets (0, 1) -> 70/100; low-contention secrets (2, 3) -> 30/100. -/
def sqProbeRate (s : Nat) : Nat :=
  if s < 2 then 70 else 30

/-- Half-isolated shared-queue canary timeout rates (kappa/2) on D = 100:
    high-contention secrets (0, 1) -> 60/100; low-contention secrets (2, 3) -> 40/100. -/
def sqHalfRate (s : Nat) : Nat :=
  if s < 2 then 60 else 40

/-- Theorem 14 (Concrete Counterexample — Shared-Queue Contention & +42% 3-Probe
    Majority Amplification): At D = 100, rLo = 15, rHi = 95, cLo = 30, cHi = 70:
    - Single-probe shared-queue L1 = 6,400 on D^2 (0.640),
    - Half-isolated (cLo = 40, cHi = 60) L1 = 3,200 (exact 50% attenuation),
    - 3-probe majority vote L1 = 90,880,000 on D^4 (0.9088) > 64,000,000 = D^2 * 6,400
      (exact +42% leakage amplification!). -/
theorem T1_6o_counterexample_single_and_maj3_amplification :
    sqEp2L1 100 15 95 sqProbeRate 0 2 = 6400 ∧
    sqEp2L1 100 15 95 sqHalfRate 0 2 = 3200 ∧
    maj3Ep2L1 100 15 95 sqProbeRate 0 2 = 90880000 ∧
    100 * 100 * sqEp2L1 100 15 95 sqProbeRate 0 2 <
      maj3Ep2L1 100 15 95 sqProbeRate 0 2 := by
  decide

/-- Theorem 15 (Concrete Witness — Isolated-Slot / Quiescent-Drain Restoration &
    Pareto Dominance): At D = 100, q1 = 50, rLo = 15, rHi = 95, c0 = 50, K = 4,
    cDrain = 60: isolated queue achieves exact L1 = 0 (both Ep2 marginal and joint),
    restores exact 25% prior Bayes (10,000 / 40,000), and strictly beats
    ObliviousRetry2 in total amortized cost (68,000 < 80,000, i.e., 1.70x vs 2.00x,
    -15.0% cost). -/
theorem T1_6o_witness_isolated_drain_restoration_and_pareto :
    sqEp2L1 100 15 95 (fun _ => 50) 0 2 = 0 ∧
    sqJointL1 100 50 15 95 (fun _ => 50) 0 2 = 0 ∧
    bayesSuccessMass S4 cohortObs prior4 (sqEp2Kernel 100 15 95 (fun _ => 50)) = 10000 ∧
    isolatedTotalCostK 100 15 95 50 4 60 = 68000 ∧
    obliviousTotalCostK 100 4 = 80000 ∧
    isolatedTotalCostK 100 15 95 50 4 60 < obliviousTotalCostK 100 4 := by
  decide

end AC.SharedQueueCanary
