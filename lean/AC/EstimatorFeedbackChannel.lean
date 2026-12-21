/-
  AC.EstimatorFeedbackChannel — Theorem T1.6m: Second-Order Estimator Feedback
  Channel, Retroactive Decoy De-Anonymization, and Exogenous Canary-Probe
  Recalibration (Closing RQ-C36-3).

  Addresses the direct stateful-recalibration vulnerability opened by T1.6l
  (Online Recalibration under Drift):
    T1.6l showed that online recalibration restores exact zero single-turn L1
    divergence under non-stationary drift. However, when a stateful online
    recalibrator updates Episode 2's decoy target r_t from Episode 1's internal
    genuine Round-1 timeout indicator X_1 in {0, 1}, Episode 2's public
    Round-2 rate L_2 leaks Episode 1's secret s_1 — and retroactively
    de-anonymizes Episode 1's synthetic decoys — even when Episode 1 itself
    is 100% T1.6k-equalized.

  Key machine-checked results (pure Lean 4 Nat arithmetic, no admitted goals, no postulated declarations):
  1. T1_6m_joint_mass_conservation
  2. T1_6m_ep1_marginal_zero_l1
  3. T1_6m_ep2_marginal_exact_l1
  4. T1_6m_joint_two_episode_exact_l1
  5. T1_6m_zero_feedback_iff
  6. T1_6m_feedback_impossibility
  7. T1_6m_damping_linear_attenuation
  8. T1_6m_retroactive_decoy_deanonymization
  9. T1_6m_public_feedback_zero_advantage
  10. T1_6m_exogenous_canary_zero_advantage
  11. T1_6m_exogenous_canary_bandwidth_dominance
  12. T1_6m_counterexample_stateful_feedback
  13. T1_6m_witness_public_and_canary_restoration
-/

import AC.DriftDecoyEqualization

namespace AC.EstimatorFeedbackChannel

open AC.GeneralProbTINI
open AC.BatchOblivious
open AC.FullCohortRetry
open AC.DecoyRetryEqualization
open AC.DriftDecoyEqualization

/-! ### Part 1: Two-Episode Public Transcript Space & Stateful Feedback Kernel -/

/-- Joint 2-episode public round-count observation (L1, L2) in {1, 2} x {1, 2}. -/
inductive TwoEpObs where
  | o11
  | o12
  | o21
  | o22
  deriving DecidableEq, Repr

/-- Exhaustive enumeration of the 4 joint 2-episode observations. -/
def twoEpObs : List TwoEpObs := [.o11, .o12, .o21, .o22]

/-- Episode 1's locally T1.6k-equalized marginal kernel on denominator D. -/
def ep1MarginalKernel {S : Type} (D q1 : Nat) (_s : S) (o : CohortOutcome) : Nat :=
  match o with
  | .L1 => D - q1
  | .L2 => q1

/-- Episode 2's marginal kernel on denominator D^2 induced by a stateful
    recalibrator that sets Episode 2's Round-2 target to rHi after a genuine
    Episode-1 timeout (X1 = 1) and rLo after no timeout (X1 = 0). -/
def statefulEp2MarginalKernel {S : Type} (D rLo rHi : Nat) (p : S → Nat) (s : S)
    (o : CohortOutcome) : Nat :=
  match o with
  | .L1 => p s * (D - rHi) + (D - p s) * (D - rLo)
  | .L2 => p s * rHi + (D - p s) * rLo

/-- Joint 2-episode kernel (L1, L2) on denominator D^2 when Episode 1 is
    perfectly T1.6k-equalized at ceiling q1 >= p(s) and Episode 2 reacts to
    Episode 1's internal genuine timeout indicator X1 in {0, 1}. -/
def statefulFeedbackKernel {S : Type} (D q1 rLo rHi : Nat) (p : S → Nat) (s : S)
    (o : TwoEpObs) : Nat :=
  match o with
  | .o11 => (D - q1) * (D - rLo)
  | .o12 => (D - q1) * rLo
  | .o21 => p s * (D - rHi) + (q1 - p s) * (D - rLo)
  | .o22 => p s * rHi + (q1 - p s) * rLo

/-! ### Part 2: Helper Arithmetic Theorems -/

private theorem natDist_add_left (c a b : Nat) :
    natDist (c + a) (c + b) = natDist a b := by
  unfold natDist
  omega

private theorem max_mul_right (a b c : Nat) :
    max (a * c) (b * c) = max a b * c := by
  by_cases h : a ≤ b
  · have h1 : a * c ≤ b * c := Nat.mul_le_mul_right c h
    rw [Nat.max_eq_right h, Nat.max_eq_right h1]
  · have h' : b ≤ a := Nat.le_of_not_ge h
    have h1 : b * c ≤ a * c := Nat.mul_le_mul_right c h'
    rw [Nat.max_eq_left h', Nat.max_eq_left h1]

private theorem maxList_mul_const {S : Type} (secrets : List S) (prior : S → Nat) (c : Nat) :
    maxList secrets (fun s => prior s * c) = maxList secrets prior * c := by
  induction secrets with
  | nil => simp [maxList]
  | cons x xs ih =>
    simp only [maxList, List.foldr] at ih ⊢
    rw [ih]
    exact max_mul_right (prior x) (List.foldr (fun x acc => max (prior x) acc) 0 xs) c

private theorem linear_mix_form (q p rLo rHi : Nat) (hp : p ≤ q) (hr : rLo ≤ rHi) :
    p * rHi + (q - p) * rLo = q * rLo + p * (rHi - rLo) := by
  have h1 : p * rHi = p * rLo + p * (rHi - rLo) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
  have h2 : p * rLo + (q - p) * rLo = q * rLo := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hp]
  omega

private theorem linear_comp_form (D q p rLo rHi : Nat)
    (hp : p ≤ q) (hr : rLo ≤ rHi) (hrD : rHi ≤ D) :
    p * (D - rHi) + (q - p) * (D - rLo) = q * (D - rLo) - p * (rHi - rLo) := by
  have h1 : p * (D - rLo) = p * (D - rHi) + p * (rHi - rLo) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have h2 : p * (D - rLo) + (q - p) * (D - rLo) = q * (D - rLo) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hp]
  omega

/-! ### Part 3: Mass Conservation, Local Ep1 Safety, and Exact Second-Order L1 -/

/-- Theorem T1.6m (Joint Mass Conservation): the 4 joint outcomes sum to D * D. -/
theorem T1_6m_joint_mass_conservation {S : Type}
    (D q1 rLo rHi : Nat) (p : S → Nat) (s : S)
    (hq : q1 ≤ D) (hp : p s ≤ q1) (hr : rLo ≤ rHi) (hrD : rHi ≤ D) :
    sumList twoEpObs (statefulFeedbackKernel D q1 rLo rHi p s) = D * D := by
  simp only [twoEpObs, sumList, List.foldr, statefulFeedbackKernel]
  have h12 : (D - q1) * (D - rLo) + (D - q1) * rLo = (D - q1) * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_trans hr hrD)]
  have h21 : p s * (D - rHi) + p s * rHi = p s * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hrD]
  have h22 : (q1 - p s) * (D - rLo) + (q1 - p s) * rLo = (q1 - p s) * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_trans hr hrD)]
  have h2 : p s * D + (q1 - p s) * D = q1 * D := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hp]
  have htot : (D - q1) * D + q1 * D = D * D := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hq]
  omega

/-- Theorem T1.6m (Episode 1 Marginal Zero Leakage): Episode 1 alone has L1 = 0
    and exact prior Bayes mass maxPrior * D. -/
theorem T1_6m_ep1_marginal_zero_l1 {S : Type}
    (secrets : List S) (prior : S → Nat) (D q1 : Nat) (hq : q1 ≤ D) :
    (∀ s1 s2 : S, l1Div cohortObs (ep1MarginalKernel D q1 s1) (ep1MarginalKernel D q1 s2) = 0) ∧
    bayesSuccessMass secrets cohortObs prior (ep1MarginalKernel D q1) =
      maxList secrets prior * D := by
  refine ⟨?_, ?_⟩
  · intro s1 s2
    simp [l1Div, cohortObs, sumList, ep1MarginalKernel, natDist]
  · simp only [bayesSuccessMass, cohortObs, sumList, List.foldr, Nat.add_zero,
      ep1MarginalKernel]
    rw [maxList_mul_const secrets prior (D - q1), maxList_mul_const secrets prior q1,
        ← Nat.mul_add, Nat.sub_add_cancel hq]

/-- Theorem T1.6m (Exact Episode-2 Marginal L1 Divergence). -/
theorem T1_6m_ep2_marginal_exact_l1 {S : Type}
    (D rLo rHi : Nat) (p : S → Nat) (s1 s2 : S)
    (hp1 : p s1 ≤ D) (hp2 : p s2 ≤ D) (hr : rLo ≤ rHi) (hrD : rHi ≤ D) :
    l1Div cohortObs (statefulEp2MarginalKernel D rLo rHi p s1)
      (statefulEp2MarginalKernel D rLo rHi p s2) =
    2 * (rHi - rLo) * natDist (p s1) (p s2) := by
  simp only [l1Div, cohortObs, sumList, List.foldr, Nat.add_zero,
    statefulEp2MarginalKernel]
  rw [linear_comp_form D D (p s1) rLo rHi hp1 hr hrD,
      linear_comp_form D D (p s2) rLo rHi hp2 hr hrD,
      linear_mix_form D (p s1) rLo rHi hp1 hr,
      linear_mix_form D (p s2) rLo rHi hp2 hr]
  have hle1 : p s1 * (rHi - rLo) ≤ D * (D - rLo) := Nat.mul_le_mul hp1 (by omega)
  have hle2 : p s2 * (rHi - rLo) ≤ D * (D - rLo) := Nat.mul_le_mul hp2 (by omega)
  rw [natDist_sub_left (D * (D - rLo)) _ _ hle1 hle2,
      natDist_add_left (D * rLo),
      DecoyRetryEqualization.natDist_mul_right (p s1) (p s2) (rHi - rLo)]
  have hcomm : natDist (p s1) (p s2) * (rHi - rLo) = (rHi - rLo) * natDist (p s1) (p s2) :=
    Nat.mul_comm _ _
  rw [hcomm, Nat.mul_assoc]
  omega

/-- Theorem T1.6m (Exact Joint Two-Episode L1 Divergence). -/
theorem T1_6m_joint_two_episode_exact_l1 {S : Type}
    (D q1 rLo rHi : Nat) (p : S → Nat) (s1 s2 : S)
    (hp1 : p s1 ≤ q1) (hp2 : p s2 ≤ q1) (hr : rLo ≤ rHi) (hrD : rHi ≤ D) :
    l1Div twoEpObs (statefulFeedbackKernel D q1 rLo rHi p s1)
      (statefulFeedbackKernel D q1 rLo rHi p s2) =
    2 * (rHi - rLo) * natDist (p s1) (p s2) := by
  simp only [l1Div, twoEpObs, sumList, List.foldr, Nat.add_zero,
    statefulFeedbackKernel]
  have h11 : natDist ((D - q1) * (D - rLo)) ((D - q1) * (D - rLo)) = 0 := natDist_self _
  have h12 : natDist ((D - q1) * rLo) ((D - q1) * rLo) = 0 := natDist_self _
  rw [h11, h12, Nat.zero_add, Nat.zero_add,
      linear_comp_form D q1 (p s1) rLo rHi hp1 hr hrD,
      linear_comp_form D q1 (p s2) rLo rHi hp2 hr hrD,
      linear_mix_form q1 (p s1) rLo rHi hp1 hr,
      linear_mix_form q1 (p s2) rLo rHi hp2 hr]
  have hle1 : p s1 * (rHi - rLo) ≤ q1 * (D - rLo) := Nat.mul_le_mul hp1 (by omega)
  have hle2 : p s2 * (rHi - rLo) ≤ q1 * (D - rLo) := Nat.mul_le_mul hp2 (by omega)
  rw [natDist_sub_left (q1 * (D - rLo)) _ _ hle1 hle2,
      natDist_add_left (q1 * rLo),
      DecoyRetryEqualization.natDist_mul_right (p s1) (p s2) (rHi - rLo)]
  have hcomm : natDist (p s1) (p s2) * (rHi - rLo) = (rHi - rLo) * natDist (p s1) (p s2) :=
    Nat.mul_comm _ _
  rw [hcomm, Nat.mul_assoc]
  omega

/-- Theorem T1.6m (Necessary and Sufficient Zero-Feedback Condition). -/
theorem T1_6m_zero_feedback_iff {S : Type}
    (D q1 rLo rHi : Nat) (p : S → Nat) (s1 s2 : S)
    (hp1 : p s1 ≤ q1) (hp2 : p s2 ≤ q1) (hr : rLo ≤ rHi) (hrD : rHi ≤ D) :
    l1Div twoEpObs (statefulFeedbackKernel D q1 rLo rHi p s1)
      (statefulFeedbackKernel D q1 rLo rHi p s2) = 0 ↔
    rHi = rLo ∨ p s1 = p s2 := by
  rw [T1_6m_joint_two_episode_exact_l1 D q1 rLo rHi p s1 s2 hp1 hp2 hr hrD]
  constructor
  · intro h
    rw [Nat.mul_assoc] at h
    have hmul : (rHi - rLo) * natDist (p s1) (p s2) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul with h1 | h2
    · left; omega
    · right; exact (natDist_eq_zero_iff _ _).mp h2
  · intro h
    rcases h with rfl | hp
    · simp
    · simp [hp, natDist_self]

/-- Theorem T1.6m (Stateful Feedback Impossibility). -/
theorem T1_6m_feedback_impossibility {S : Type}
    (D q1 rLo rHi : Nat) (p : S → Nat) (s1 s2 : S)
    (hp1 : p s1 ≤ q1) (hp2 : p s2 ≤ q1)
    (hr : rLo < rHi) (hrD : rHi ≤ D) (hneq : p s1 ≠ p s2) :
    0 < l1Div twoEpObs (statefulFeedbackKernel D q1 rLo rHi p s1)
      (statefulFeedbackKernel D q1 rLo rHi p s2) := by
  have hiff := T1_6m_zero_feedback_iff D q1 rLo rHi p s1 s2 hp1 hp2 (Nat.le_of_lt hr) hrD
  have hne : l1Div twoEpObs (statefulFeedbackKernel D q1 rLo rHi p s1)
      (statefulFeedbackKernel D q1 rLo rHi p s2) ≠ 0 := by
    intro h0
    rcases hiff.mp h0 with h1 | h2
    · omega
    · exact hneq h2
  omega

/-- Theorem T1.6m (EWMA Damping Linear Attenuation). -/
theorem T1_6m_damping_linear_attenuation {S : Type}
    (D q1 rLo rHi rLo' rHi' : Nat) (p : S → Nat) (s1 s2 : S)
    (hp1 : p s1 ≤ q1) (hp2 : p s2 ≤ q1)
    (hr : rLo ≤ rHi) (hrD : rHi ≤ D)
    (hr' : rLo' ≤ rHi') (hrD' : rHi' ≤ D) :
    (rHi - rLo) * l1Div twoEpObs (statefulFeedbackKernel D q1 rLo' rHi' p s1)
      (statefulFeedbackKernel D q1 rLo' rHi' p s2) =
    (rHi' - rLo') * l1Div twoEpObs (statefulFeedbackKernel D q1 rLo rHi p s1)
      (statefulFeedbackKernel D q1 rLo rHi p s2) := by
  rw [T1_6m_joint_two_episode_exact_l1 D q1 rLo' rHi' p s1 s2 hp1 hp2 hr' hrD',
      T1_6m_joint_two_episode_exact_l1 D q1 rLo rHi p s1 s2 hp1 hp2 hr hrD]
  ac_rfl

/-- Theorem T1.6m (Retroactive Decoy De-Anonymization): observing L2 = 2 strictly
    raises the posterior odds that Episode 1's L1 = 2 was a genuine timeout (X1 = 1)
    rather than a synthetic decoy (X1 = 0). -/
theorem T1_6m_retroactive_decoy_deanonymization
    (q1 p rLo rHi : Nat) (hp0 : 0 < p) (hpq : p < q1) (hr : rLo < rHi) :
    p * (p * rHi + (q1 - p) * rLo) < (p * rHi) * q1 := by
  have hlin : p * rHi + (q1 - p) * rLo = q1 * rLo + p * (rHi - rLo) :=
    linear_mix_form q1 p rLo rHi (Nat.le_of_lt hpq) (Nat.le_of_lt hr)
  rw [hlin]
  have hsplit : rHi * q1 = q1 * rLo + q1 * (rHi - rLo) := by
    rw [Nat.mul_comm rHi q1, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hr)]
  have hrhs : (p * rHi) * q1 = p * (q1 * rLo + q1 * (rHi - rLo)) := by
    rw [Nat.mul_assoc, hsplit]
  rw [hrhs]
  apply Nat.mul_lt_mul_of_pos_left _ hp0
  apply Nat.add_lt_add_left
  exact Nat.mul_lt_mul_of_pos_right hpq (Nat.sub_pos_of_lt hr)

/-! ### Part 4: Estimator-Isolation Defenses (Public-Transcript & Exogenous Canary Probe) -/

/-- Defense 1 (PublicTranscript-Feedback): Episode 2's target depends strictly on L1. -/
def publicFeedbackKernel {S : Type} (D q1 rPub1 rPub2 : Nat) (_s : S) (o : TwoEpObs) : Nat :=
  match o with
  | .o11 => (D - q1) * (D - rPub1)
  | .o12 => (D - q1) * rPub1
  | .o21 => q1 * (D - rPub2)
  | .o22 => q1 * rPub2

/-- Theorem T1.6m (Public-Transcript Feedback Zero Leakage & Prior Bayes Restoration). -/
theorem T1_6m_public_feedback_zero_advantage {S : Type}
    (secrets : List S) (prior : S → Nat) (D q1 rPub1 rPub2 : Nat)
    (hq : q1 ≤ D) (hr1 : rPub1 ≤ D) (hr2 : rPub2 ≤ D) :
    (∀ s1 s2 : S,
      l1Div twoEpObs (publicFeedbackKernel D q1 rPub1 rPub2 s1)
        (publicFeedbackKernel D q1 rPub1 rPub2 s2) = 0) ∧
    bayesSuccessMass secrets twoEpObs prior (publicFeedbackKernel D q1 rPub1 rPub2) =
      maxList secrets prior * (D * D) := by
  refine ⟨?_, ?_⟩
  · intro s1 s2
    simp [l1Div, twoEpObs, sumList, publicFeedbackKernel, natDist]
  · simp only [bayesSuccessMass, twoEpObs, sumList, List.foldr, Nat.add_zero,
      publicFeedbackKernel]
    rw [maxList_mul_const, maxList_mul_const, maxList_mul_const, maxList_mul_const]
    have h1 : (D - q1) * (D - rPub1) + (D - q1) * rPub1 = (D - q1) * D := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hr1]
    have h2 : q1 * (D - rPub2) + q1 * rPub2 = q1 * D := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hr2]
    have htot : (D - q1) * D + q1 * D = D * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq]
    have hsum :
        maxList secrets prior * ((D - q1) * (D - rPub1)) +
        (maxList secrets prior * ((D - q1) * rPub1) +
        (maxList secrets prior * (q1 * (D - rPub2)) +
         maxList secrets prior * (q1 * rPub2))) =
        maxList secrets prior *
          (((D - q1) * (D - rPub1) + (D - q1) * rPub1) +
           (q1 * (D - rPub2) + q1 * rPub2)) := by
      simp only [Nat.mul_add, Nat.add_assoc]
    rw [hsum, h1, h2, htot]

/-- Defense 2 (ExogenousCanary-Recal): Episode 2's target depends strictly on an
    exogenous secret-independent canary probe (timeout mass pProbe <= D). -/
def canaryEp2Mass (D pProbe rLo rHi : Nat) : Nat :=
  pProbe * rHi + (D - pProbe) * rLo

def exogenousCanaryKernel {S : Type} (D q1 pProbe rLo rHi : Nat) (_s : S) (o : TwoEpObs) : Nat :=
  match o with
  | .o11 => (D - q1) * (D * D - canaryEp2Mass D pProbe rLo rHi)
  | .o12 => (D - q1) * canaryEp2Mass D pProbe rLo rHi
  | .o21 => q1 * (D * D - canaryEp2Mass D pProbe rLo rHi)
  | .o22 => q1 * canaryEp2Mass D pProbe rLo rHi

private theorem canaryEp2Mass_le (D pProbe rLo rHi : Nat)
    (hp : pProbe ≤ D) (hrLo : rLo ≤ D) (hrHi : rHi ≤ D) :
    canaryEp2Mass D pProbe rLo rHi ≤ D * D := by
  unfold canaryEp2Mass
  have h1 : pProbe * rHi ≤ pProbe * D := Nat.mul_le_mul_left pProbe hrHi
  have h2 : (D - pProbe) * rLo ≤ (D - pProbe) * D := Nat.mul_le_mul_left (D - pProbe) hrLo
  have h3 : pProbe * D + (D - pProbe) * D = D * D := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hp]
  omega

/-- Theorem T1.6m (Exogenous Canary-Probe Zero Leakage & Prior Bayes Restoration). -/
theorem T1_6m_exogenous_canary_zero_advantage {S : Type}
    (secrets : List S) (prior : S → Nat) (D q1 pProbe rLo rHi : Nat)
    (hq : q1 ≤ D) (hp : pProbe ≤ D) (hrLo : rLo ≤ D) (hrHi : rHi ≤ D) :
    (∀ s1 s2 : S,
      l1Div twoEpObs (exogenousCanaryKernel D q1 pProbe rLo rHi s1)
        (exogenousCanaryKernel D q1 pProbe rLo rHi s2) = 0) ∧
    bayesSuccessMass secrets twoEpObs prior (exogenousCanaryKernel D q1 pProbe rLo rHi) =
      maxList secrets prior * (D * (D * D)) := by
  have hc : canaryEp2Mass D pProbe rLo rHi ≤ D * D :=
    canaryEp2Mass_le D pProbe rLo rHi hp hrLo hrHi
  refine ⟨?_, ?_⟩
  · intro s1 s2
    simp [l1Div, twoEpObs, sumList, exogenousCanaryKernel, natDist]
  · simp only [bayesSuccessMass, twoEpObs, sumList, List.foldr, Nat.add_zero,
      exogenousCanaryKernel]
    rw [maxList_mul_const, maxList_mul_const, maxList_mul_const, maxList_mul_const]
    have h1 : (D - q1) * (D * D - canaryEp2Mass D pProbe rLo rHi) +
        (D - q1) * canaryEp2Mass D pProbe rLo rHi = (D - q1) * (D * D) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hc]
    have h2 : q1 * (D * D - canaryEp2Mass D pProbe rLo rHi) +
        q1 * canaryEp2Mass D pProbe rLo rHi = q1 * (D * D) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hc]
    have htot : (D - q1) * (D * D) + q1 * (D * D) = D * (D * D) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq]
    have hsum :
        maxList secrets prior * ((D - q1) * (D * D - canaryEp2Mass D pProbe rLo rHi)) +
        (maxList secrets prior * ((D - q1) * canaryEp2Mass D pProbe rLo rHi) +
        (maxList secrets prior * (q1 * (D * D - canaryEp2Mass D pProbe rLo rHi)) +
         maxList secrets prior * (q1 * canaryEp2Mass D pProbe rLo rHi))) =
        maxList secrets prior *
          (((D - q1) * (D * D - canaryEp2Mass D pProbe rLo rHi) +
            (D - q1) * canaryEp2Mass D pProbe rLo rHi) +
           (q1 * (D * D - canaryEp2Mass D pProbe rLo rHi) +
            q1 * canaryEp2Mass D pProbe rLo rHi)) := by
      simp only [Nat.mul_add, Nat.add_assoc]
    rw [hsum, h1, h2, htot]

/-- Expected 2-episode total round numerator on denominator D^2 for ExogenousCanary-Recal. -/
def canaryTwoEpBandwidthNum (D q1 pProbe rLo rHi : Nat) : Nat :=
  2 * (D * D) + q1 * D + canaryEp2Mass D pProbe rLo rHi

/-- Theorem T1.6m (Exogenous Canary Strict Bandwidth Dominance over ObliviousRetry(2)). -/
theorem T1_6m_exogenous_canary_bandwidth_dominance
    (D q1 pProbe rLo rHi : Nat)
    (hD : 0 < D) (hq : q1 < D) (hp : pProbe ≤ D) (hrLo : rLo ≤ D) (hrHi : rHi ≤ D) :
    canaryTwoEpBandwidthNum D q1 pProbe rLo rHi < 4 * (D * D) := by
  unfold canaryTwoEpBandwidthNum
  have hc : canaryEp2Mass D pProbe rLo rHi ≤ D * D :=
    canaryEp2Mass_le D pProbe rLo rHi hp hrLo hrHi
  have hqD : q1 * D < D * D := Nat.mul_lt_mul_of_pos_right hq hD
  omega

/-! ### Part 5: Minimal 4-Secret Counterexamples & Restoration Witnesses -/

/-- Heterogeneous timeout vector p = [9, 9, 1, 1] on D = 10. -/
def pAsym91 (s : Nat) : Nat := if s < 2 then 9 else 1

/-- Theorem T1.6m (Counterexample — Stateful Online Recalibration Leaks +16.0 pp
    Despite 0-Leak Episode 1, and Damping Halves L1 to +8.0 pp). -/
theorem T1_6m_counterexample_stateful_feedback :
    l1Div cohortObs (ep1MarginalKernel 10 9 (0 : Nat)) (ep1MarginalKernel 10 9 (2 : Nat)) = 0 ∧
    bayesSuccessMass S4 cohortObs prior4 (ep1MarginalKernel 10 9) = 10 ∧
    l1Div twoEpObs (statefulFeedbackKernel 10 9 2 10 pAsym91 0)
      (statefulFeedbackKernel 10 9 2 10 pAsym91 2) = 128 ∧
    bayesSuccessMass S4 twoEpObs prior4 (statefulFeedbackKernel 10 9 2 10 pAsym91) = 164 ∧
    l1Div twoEpObs (statefulFeedbackKernel 10 9 5 9 pAsym91 0)
      (statefulFeedbackKernel 10 9 5 9 pAsym91 2) = 64 ∧
    bayesSuccessMass S4 twoEpObs prior4 (statefulFeedbackKernel 10 9 5 9 pAsym91) = 132 ∧
    maxList S4 prior4 * (10 * 10) = 100 := by
  decide

/-- Theorem T1.6m (Witness — Public-Transcript & Exogenous Canary Restore Exact
    25.0% Bayes Below 2x Bandwidth). -/
theorem T1_6m_witness_public_and_canary_restoration :
    l1Div twoEpObs (publicFeedbackKernel 10 9 2 9 (0 : Nat))
      (publicFeedbackKernel 10 9 2 9 (2 : Nat)) = 0 ∧
    bayesSuccessMass S4 twoEpObs prior4 (publicFeedbackKernel 10 9 2 9) = 100 ∧
    l1Div twoEpObs (exogenousCanaryKernel 10 9 5 4 9 (0 : Nat))
      (exogenousCanaryKernel 10 9 5 4 9 (2 : Nat)) = 0 ∧
    bayesSuccessMass S4 twoEpObs prior4 (exogenousCanaryKernel 10 9 5 4 9) = 1000 ∧
    canaryTwoEpBandwidthNum 10 9 5 4 9 = 355 ∧
    canaryTwoEpBandwidthNum 10 9 5 4 9 < 4 * (10 * 10) := by
  decide

end AC.EstimatorFeedbackChannel
