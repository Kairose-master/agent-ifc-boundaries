/-
  AC.HeavyTailFailClosed — Theorem T1.6q: Heavy-Tail Unbounded Drains,
  the Fail-Closed Amplification Paradox, and Necessity & Sufficiency of
  Baseline-Matched Fallback (Closing RQ-C40-1).

  T1.6p proved that FixedDeadline-Pad (B >= d_max) restores exact joint L1 = 0
  when serving-queue drains admit a finite worst-case bound d_max. Under
  heavy-tailed or unbounded serving-queue drains (no finite d_max), any fixed
  deadline B incurs a secret-dependent overrun probability u(s) = Pr[tau_drain(s) > B]
  with u(s1) != u(s2).

  RQ-C40-1 asks whether fail-closed fallback (skipping the canary on deadline
  overrun and defaulting to the conservative ceiling rHi) strictly dominates
  HardCutoff-Drain on privacy while bounding bandwidth below ObliviousRetry2.

  We refute this conjecture and establish the complete fallback characterization:
    1. Unified Fallback Exact L1: Any deadline-bounded policy that runs the
       clean canary (rate c0) on non-overrun (1 - u(s)) and selects rHi with
       probability cFb on overrun u(s) induces exact Episode-2 L1 on scale D^3:
         L1(Fallback(cFb)) = 2 * (rHi - rLo) * |cFb - c0| * |u(s1) - u(s2)|.
    2. Fail-Closed Amplification Paradox (Doubly Dominated): FailClosed-rHi
       (cFb = D) yields L1 = 2*(rHi - rLo)*(D - c0)*|u1 - u2|, which STRICTLY
       AMPLIFIES leakage over HardCutoff-Drain (cFb = cRes < D) by factor
       (D - c0) / (cRes - c0) > 1 AND incurs strictly higher bandwidth whenever
       u > 0. FailClosed-rHi is therefore doubly dominated by HardCutoff-Drain.
    3. FailOpen-rLo (cFb = 0) yields L1 = 2*(rHi - rLo)*c0*|u1 - u2| > 0
       whenever c0 > 0.
    4. Calibration Sensitivity: EstBaseline-Fallback (cFb = cHat) strictly
       attenuates HardCutoff-Drain iff |cHat - c0| < cRes - c0.
    5. Necessity & Sufficiency of BaselineMatch-Fallback: Under rLo < rHi and
       u1 != u2, L1(Fallback(cFb)) = 0 iff cFb = c0. Drawing a secret-independent
       local Bernoulli(c0) fallback on deadline overrun restores exact L1 = 0
       and exact uniform prior Bayes (25.0%) WITHOUT requiring a finite d_max,
       while strictly Pareto-dominating ObliviousRetry2 (2.00x) on amortized
       bandwidth cost iff D * cDead < K * (D^2 - ((D - c0)*rLo + c0*rHi)).

  Key machine-checked results (pure Lean 4 Nat arithmetic, no admitted goals, no postulated declarations):
  1.  T1_6q_fallback_mass_conservation
  2.  T1_6q_fallback_timing_marginal_zero_l1
  3.  T1_6q_fallback_exact_l1
  4.  T1_6q_fallback_zero_l1_iff
  5.  T1_6q_fail_closed_exact_l1
  6.  T1_6q_hard_cutoff_exact_l1
  7.  T1_6q_fail_closed_amplifies_hard_cutoff_l1
  8.  T1_6q_fail_closed_amplifies_hard_cutoff_bandwidth
  9.  T1_6q_fail_open_exact_l1_and_pos
  10. T1_6q_est_baseline_attenuates_hard_cutoff_iff
  11. T1_6q_baseline_match_zero_l1_and_bayes
  12. T1_6q_baseline_match_bandwidth_independent_of_overrun
  13. T1_6q_baseline_match_pareto_dominates_oblivious_iff
  14. T1_6q_heavy_tail_dominance_over_fail_closed
  15. T1_6q_counterexample_fail_closed_amplification_and_ordering
  16. T1_6q_witness_baseline_match_restoration_and_pareto
-/

import AC.QuiescentDrainTiming

namespace AC.HeavyTailFailClosed

open AC.GeneralProbTINI
open AC.BatchOblivious
open AC.FullCohortRetry
open AC.DecoyRetryEqualization
open AC.DriftDecoyEqualization
open AC.EstimatorFeedbackChannel
open AC.CanaryAmortization
open AC.SharedQueueCanary
open AC.QuiescentDrainTiming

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

/-! ### Unified Deadline-Bounded Fallback Model (Scale D^3) -/

/-- Effective rHi-selection weight on scale D^2 under deadline-bounded fallback cFb:
    non-overrun (D - u) runs clean canary c0; overrun u selects rHi with weight cFb. -/
def fallbackSelectHi (D c0 cFb u : Nat) : Nat :=
  (D - u) * c0 + u * cFb

private theorem fallbackSelectHi_le (D c0 cFb u : Nat)
    (hc0 : c0 <= D) (hcFb : cFb <= D) (hu : u <= D) :
    fallbackSelectHi D c0 cFb u <= D * D := by
  unfold fallbackSelectHi
  calc
    (D - u) * c0 + u * cFb
      <= (D - u) * D + u * D := Nat.add_le_add (Nat.mul_le_mul_left _ hc0) (Nat.mul_le_mul_left _ hcFb)
    _ = ((D - u) + u) * D := by rw [← Nat.add_mul]
    _ = D * D := by rw [Nat.sub_add_cancel hu]

private theorem fallbackSelectHi_eq_add (D c0 cFb u : Nat)
    (hge : c0 <= cFb) (hu : u <= D) :
    fallbackSelectHi D c0 cFb u = D * c0 + u * (cFb - c0) := by
  unfold fallbackSelectHi
  have h1 : (D - u) * c0 + u * c0 = D * c0 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  have h2 : u * cFb = u * c0 + u * (cFb - c0) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hge]
  omega

private theorem fallbackSelectHi_eq_sub (D c0 cFb u : Nat)
    (hle : cFb <= c0) (hu : u <= D) :
    fallbackSelectHi D c0 cFb u + u * (c0 - cFb) = D * c0 := by
  unfold fallbackSelectHi
  have h1 : (D - u) * c0 + u * c0 = D * c0 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  have h2 : u * cFb + u * (c0 - cFb) = u * c0 := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hle]
  omega

/-- Episode-2 Round-2 weight (scaled by D^3) under deadline-bounded fallback cFb. -/
def fallbackEp2R2 (D c0 cFb rLo rHi u : Nat) : Nat :=
  (D * D - fallbackSelectHi D c0 cFb u) * rLo + fallbackSelectHi D c0 cFb u * rHi

/-- Episode-2 Round-1 weight (scaled by D^3) under deadline-bounded fallback cFb. -/
def fallbackEp2R1 (D c0 cFb rLo rHi u : Nat) : Nat :=
  D * D * D - fallbackEp2R2 D c0 cFb rLo rHi u

private theorem fallbackEp2R2_le (D c0 cFb rLo rHi u : Nat)
    (hc0 : c0 <= D) (hcFb : cFb <= D)
    (hlo : rLo <= D) (hhi : rHi <= D) (hu : u <= D) :
    fallbackEp2R2 D c0 cFb rLo rHi u <= D * D * D := by
  unfold fallbackEp2R2
  have hsel : fallbackSelectHi D c0 cFb u <= D * D :=
    fallbackSelectHi_le D c0 cFb u hc0 hcFb hu
  calc
    (D * D - fallbackSelectHi D c0 cFb u) * rLo + fallbackSelectHi D c0 cFb u * rHi
      <= (D * D - fallbackSelectHi D c0 cFb u) * D + fallbackSelectHi D c0 cFb u * D :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hlo) (Nat.mul_le_mul_left _ hhi)
    _ = ((D * D - fallbackSelectHi D c0 cFb u) + fallbackSelectHi D c0 cFb u) * D := by
        rw [← Nat.add_mul]
    _ = D * D * D := by rw [Nat.sub_add_cancel hsel]

private theorem fallbackEp2R2_eq_base_add (D c0 cFb rLo rHi u : Nat)
    (hc0 : c0 <= D) (hcFb : cFb <= D) (hr : rLo <= rHi) (hu : u <= D) :
    fallbackEp2R2 D c0 cFb rLo rHi u =
      D * D * rLo + fallbackSelectHi D c0 cFb u * (rHi - rLo) := by
  unfold fallbackEp2R2
  have hsel : fallbackSelectHi D c0 cFb u <= D * D :=
    fallbackSelectHi_le D c0 cFb u hc0 hcFb hu
  have h1 : (D * D - fallbackSelectHi D c0 cFb u) * rLo +
      fallbackSelectHi D c0 cFb u * rLo = D * D * rLo := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hsel]
  have h2 : fallbackSelectHi D c0 cFb u * rHi =
      fallbackSelectHi D c0 cFb u * rLo + fallbackSelectHi D c0 cFb u * (rHi - rLo) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
  omega

/-- Joint (DrainSlot, L2) kernel on scale D^3 under deadline-bounded fallback cFb:
    all mass sits in DrainSlot = Fixed (o0, o1); Slow outcomes (o2, o3) have 0 mass. -/
def fallbackJoint (D c0 cFb rLo rHi u : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => fallbackEp2R1 D c0 cFb rLo rHi u
  | ⟨1, _⟩ => fallbackEp2R2 D c0 cFb rLo rHi u
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-! ### Part 1: Mass Conservation, Zero Timing Marginal, Exact Unified L1 & Zero-L1 Iff -/

/-- Theorem 1: Deadline-bounded fallback joint kernel conserves total mass D^3. -/
theorem T1_6q_fallback_mass_conservation
    (D c0 cFb rLo rHi u : Nat)
    (hc0 : c0 <= D) (hcFb : cFb <= D)
    (hlo : rLo <= D) (hhi : rHi <= D) (hu : u <= D) :
    fallbackJoint D c0 cFb rLo rHi u ⟨0, by decide⟩ +
    fallbackJoint D c0 cFb rLo rHi u ⟨1, by decide⟩ +
    fallbackJoint D c0 cFb rLo rHi u ⟨2, by decide⟩ +
    fallbackJoint D c0 cFb rLo rHi u ⟨3, by decide⟩ = D * D * D := by
  have hle : fallbackEp2R2 D c0 cFb rLo rHi u <= D * D * D :=
    fallbackEp2R2_le D c0 cFb rLo rHi u hc0 hcFb hlo hhi hu
  simp only [fallbackJoint, Nat.add_zero, fallbackEp2R1]
  exact Nat.sub_add_cancel hle

/-- Theorem 2: Under any deadline-bounded fallback cFb, marginal DrainSlot timing L1 = 0. -/
theorem T1_6q_fallback_timing_marginal_zero_l1
    (D c0 cFb rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hcFb : cFb <= D)
    (hlo : rLo <= D) (hhi : rHi <= D) (hu1 : u1 <= D) (hu2 : u2 <= D) :
    l1Two
      (fallbackJoint D c0 cFb rLo rHi u1 ⟨0, by decide⟩ + fallbackJoint D c0 cFb rLo rHi u1 ⟨1, by decide⟩)
      (fallbackJoint D c0 cFb rLo rHi u1 ⟨2, by decide⟩ + fallbackJoint D c0 cFb rLo rHi u1 ⟨3, by decide⟩)
      (fallbackJoint D c0 cFb rLo rHi u2 ⟨0, by decide⟩ + fallbackJoint D c0 cFb rLo rHi u2 ⟨1, by decide⟩)
      (fallbackJoint D c0 cFb rLo rHi u2 ⟨2, by decide⟩ + fallbackJoint D c0 cFb rLo rHi u2 ⟨3, by decide⟩) = 0 := by
  have hle1 := fallbackEp2R2_le D c0 cFb rLo rHi u1 hc0 hcFb hlo hhi hu1
  have hle2 := fallbackEp2R2_le D c0 cFb rLo rHi u2 hc0 hcFb hlo hhi hu2
  simp only [l1Two, fallbackJoint, fallbackEp2R1, Nat.add_zero]
  rw [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2]
  unfold natDist
  simp

private theorem natDist_fallbackSelectHi (D c0 cFb u1 u2 : Nat)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    natDist (fallbackSelectHi D c0 cFb u1) (fallbackSelectHi D c0 cFb u2) =
      natDist cFb c0 * natDist u1 u2 := by
  by_cases h : c0 <= cFb
  · rw [fallbackSelectHi_eq_add D c0 cFb u1 h hu1, fallbackSelectHi_eq_add D c0 cFb u2 h hu2]
    rw [natDist_add_const_left (D * c0), natDist_mul_right, natDist_of_le c0 cFb h]
    exact Nat.mul_comm (natDist u1 u2) (cFb - c0)
  · have hle : cFb <= c0 := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hs1 := fallbackSelectHi_eq_sub D c0 cFb u1 hle hu1
    have hs2 := fallbackSelectHi_eq_sub D c0 cFb u2 hle hu2
    have hle1 : u1 * (c0 - cFb) <= D * c0 := by omega
    have hle2 : u2 * (c0 - cFb) <= D * c0 := by omega
    have heq1 : fallbackSelectHi D c0 cFb u1 = D * c0 - u1 * (c0 - cFb) := by omega
    have heq2 : fallbackSelectHi D c0 cFb u2 = D * c0 - u2 * (c0 - cFb) := by omega
    rw [heq1, heq2, natDist_sub_const_left (D * c0) _ _ hle1 hle2, natDist_mul_right]
    rw [natDist_comm cFb c0, natDist_of_le cFb c0 hle]
    exact Nat.mul_comm (natDist u1 u2) (c0 - cFb)

/-- Theorem 3 (Unified Exact L1 Formula): For ANY fallback rate cFb <= D (whether
    above, equal to, or below c0), joint (DrainSlot, L2) L1 on scale D^3 is exact:
      2 * (rHi - rLo) * |cFb - c0| * |u1 - u2|. -/
theorem T1_6q_fallback_exact_l1
    (D c0 cFb rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hcFb : cFb <= D)
    (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo <= rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    l1Four (fallbackJoint D c0 cFb rLo rHi u1) (fallbackJoint D c0 cFb rLo rHi u2) =
      2 * (rHi - rLo) * natDist cFb c0 * natDist u1 u2 := by
  have hle1 := fallbackEp2R2_le D c0 cFb rLo rHi u1 hc0 hcFb hlo hhi hu1
  have hle2 := fallbackEp2R2_le D c0 cFb rLo rHi u2 hc0 hcFb hlo hhi hu2
  simp only [l1Four, fallbackJoint, fallbackEp2R1]
  have hz : natDist 0 0 = 0 := by unfold natDist; simp
  rw [hz, Nat.add_zero]
  rw [natDist_sub_const_left (D * D * D) _ _ hle1 hle2]
  rw [fallbackEp2R2_eq_base_add D c0 cFb rLo rHi u1 hc0 hcFb hr hu1]
  rw [fallbackEp2R2_eq_base_add D c0 cFb rLo rHi u2 hc0 hcFb hr hu2]
  rw [natDist_add_const_left (D * D * rLo), natDist_mul_right]
  rw [natDist_fallbackSelectHi D c0 cFb u1 u2 hu1 hu2]
  calc
    natDist cFb c0 * natDist u1 u2 * (rHi - rLo) +
      natDist cFb c0 * natDist u1 u2 * (rHi - rLo)
      = 2 * (natDist cFb c0 * natDist u1 u2 * (rHi - rLo)) := by omega
    _ = 2 * (rHi - rLo) * natDist cFb c0 * natDist u1 u2 := by
      rw [Nat.mul_comm (natDist cFb c0 * natDist u1 u2) (rHi - rLo)]
      simp only [Nat.mul_assoc]

/-- Theorem 4 (Necessity & Sufficiency of Baseline-Matched Fallback):
    Under rLo < rHi and heavy-tailed secret-dependent overrun u1 != u2,
    deadline-bounded fallback achieves zero joint L1 iff cFb = c0. -/
theorem T1_6q_fallback_zero_l1_iff
    (D c0 cFb rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hcFb : cFb <= D)
    (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo < rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hne : u1 ≠ u2) :
    l1Four (fallbackJoint D c0 cFb rLo rHi u1) (fallbackJoint D c0 cFb rLo rHi u2) = 0 ↔
      cFb = c0 := by
  rw [T1_6q_fallback_exact_l1 D c0 cFb rLo rHi u1 u2 hc0 hcFb hlo hhi (Nat.le_of_lt hr) hu1 hu2]
  have hrpos : 0 < rHi - rLo := Nat.sub_pos_of_lt hr
  have hupos : 0 < natDist u1 u2 :=
    Nat.pos_of_ne_zero (fun h => hne ((natDist_eq_zero_iff u1 u2).mp h))
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h123 | hu0
    · rcases Nat.mul_eq_zero.mp h123 with h12 | hcf0
      · rcases Nat.mul_eq_zero.mp h12 with h2 | hr0
        · exact absurd h2 (by decide)
        · omega
      · exact (natDist_eq_zero_iff cFb c0).mp hcf0
    · omega
  · intro h
    subst h
    have hz : natDist cFb cFb = 0 := (natDist_eq_zero_iff cFb cFb).mpr rfl
    rw [hz, Nat.mul_zero, Nat.zero_mul]

/-! ### Part 2: Fail-Closed Amplification Paradox & Fail-Open / EstBaseline Characterization -/

/-- Theorem 5: FailClosed-rHi (cFb = D) exact L1 = 2*(rHi - rLo)*(D - c0)*|u1 - u2|. -/
theorem T1_6q_fail_closed_exact_l1
    (D c0 rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo <= rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    l1Four (fallbackJoint D c0 D rLo rHi u1) (fallbackJoint D c0 D rLo rHi u2) =
      2 * (rHi - rLo) * (D - c0) * natDist u1 u2 := by
  rw [T1_6q_fallback_exact_l1 D c0 D rLo rHi u1 u2 hc0 (Nat.le_refl D) hlo hhi hr hu1 hu2]
  rw [natDist_of_le c0 D hc0]

/-- Theorem 6: HardCutoff-Drain (cFb = cRes) exact L1 = 2*(rHi - rLo)*(cRes - c0)*|u1 - u2|. -/
theorem T1_6q_hard_cutoff_exact_l1
    (D c0 cRes rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hcRes : cRes <= D) (hrc : c0 <= cRes)
    (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo <= rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    l1Four (fallbackJoint D c0 cRes rLo rHi u1) (fallbackJoint D c0 cRes rLo rHi u2) =
      2 * (rHi - rLo) * (cRes - c0) * natDist u1 u2 := by
  rw [T1_6q_fallback_exact_l1 D c0 cRes rLo rHi u1 u2 hc0 hcRes hlo hhi hr hu1 hu2]
  rw [natDist_of_le c0 cRes hrc]

/-- Theorem 7 (Fail-Closed Amplification Paradox — Privacy):
    Whenever c0 <= cRes < D, rLo < rHi, and u1 != u2, FailClosed-rHi (cFb = D)
    STRICTLY AMPLIFIES leakage over HardCutoff-Drain (cFb = cRes). -/
theorem T1_6q_fail_closed_amplifies_hard_cutoff_l1
    (D c0 cRes rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hcRes : cRes < D) (hrc : c0 <= cRes)
    (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo < rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hne : u1 ≠ u2) :
    l1Four (fallbackJoint D c0 cRes rLo rHi u1) (fallbackJoint D c0 cRes rLo rHi u2) <
      l1Four (fallbackJoint D c0 D rLo rHi u1) (fallbackJoint D c0 D rLo rHi u2) := by
  rw [T1_6q_hard_cutoff_exact_l1 D c0 cRes rLo rHi u1 u2 hc0 (Nat.le_of_lt hcRes) hrc hlo hhi (Nat.le_of_lt hr) hu1 hu2]
  rw [T1_6q_fail_closed_exact_l1 D c0 rLo rHi u1 u2 hc0 hlo hhi (Nat.le_of_lt hr) hu1 hu2]
  have hrpos : 0 < 2 * (rHi - rLo) := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hr)
  have hupos : 0 < natDist u1 u2 :=
    Nat.pos_of_ne_zero (fun h => hne ((natDist_eq_zero_iff u1 u2).mp h))
  have hlt : cRes - c0 < D - c0 := by omega
  have hstep : 2 * (rHi - rLo) * (cRes - c0) < 2 * (rHi - rLo) * (D - c0) :=
    Nat.mul_lt_mul_of_pos_left hlt hrpos
  exact Nat.mul_lt_mul_of_pos_right hstep hupos

/-- Theorem 8 (Fail-Closed Amplification Paradox — Bandwidth):
    Whenever cRes < D, rLo < rHi, and u > 0, FailClosed-rHi ALSO incurs strictly
    higher Episode-2 bandwidth than HardCutoff-Drain (doubly dominated!). -/
theorem T1_6q_fail_closed_amplifies_hard_cutoff_bandwidth
    (D c0 cRes rLo rHi u : Nat)
    (hc0 : c0 <= D) (hcRes : cRes < D)
    (hr : rLo < rHi)
    (hu : u <= D) (hupos : 0 < u) :
    fallbackEp2R2 D c0 cRes rLo rHi u < fallbackEp2R2 D c0 D rLo rHi u := by
  rw [fallbackEp2R2_eq_base_add D c0 cRes rLo rHi u hc0 (Nat.le_of_lt hcRes) (Nat.le_of_lt hr) hu]
  rw [fallbackEp2R2_eq_base_add D c0 D rLo rHi u hc0 (Nat.le_refl D) (Nat.le_of_lt hr) hu]
  have hsel : fallbackSelectHi D c0 cRes u < fallbackSelectHi D c0 D u := by
    unfold fallbackSelectHi
    have hmul : u * cRes < u * D := Nat.mul_lt_mul_of_pos_left hcRes hupos
    omega
  have hmul : fallbackSelectHi D c0 cRes u * (rHi - rLo) <
      fallbackSelectHi D c0 D u * (rHi - rLo) :=
    Nat.mul_lt_mul_of_pos_right hsel (Nat.sub_pos_of_lt hr)
  omega

/-- Theorem 9: FailOpen-rLo (cFb = 0) exact L1 = 2*(rHi - rLo)*c0*|u1 - u2|,
    strictly positive whenever c0 > 0, rLo < rHi, and u1 != u2. -/
theorem T1_6q_fail_open_exact_l1_and_pos
    (D c0 rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hc0pos : 0 < c0)
    (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo < rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hne : u1 ≠ u2) :
    l1Four (fallbackJoint D c0 0 rLo rHi u1) (fallbackJoint D c0 0 rLo rHi u2) =
      2 * (rHi - rLo) * c0 * natDist u1 u2 ∧
    0 < l1Four (fallbackJoint D c0 0 rLo rHi u1) (fallbackJoint D c0 0 rLo rHi u2) := by
  have heq : l1Four (fallbackJoint D c0 0 rLo rHi u1) (fallbackJoint D c0 0 rLo rHi u2) =
      2 * (rHi - rLo) * c0 * natDist u1 u2 := by
    rw [T1_6q_fallback_exact_l1 D c0 0 rLo rHi u1 u2 hc0 (Nat.zero_le D) hlo hhi (Nat.le_of_lt hr) hu1 hu2]
    have hd : natDist 0 c0 = c0 := by unfold natDist; omega
    rw [hd]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hupos : 0 < natDist u1 u2 :=
    Nat.pos_of_ne_zero (fun h => hne ((natDist_eq_zero_iff u1 u2).mp h))
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hr)) hc0pos) hupos

/-- Theorem 10 (Calibration Sensitivity): Under c0 <= cRes <= D, rLo < rHi, u1 != u2,
    EstBaseline-Fallback(cHat) strictly attenuates HardCutoff-Drain iff |cHat - c0| < cRes - c0. -/
theorem T1_6q_est_baseline_attenuates_hard_cutoff_iff
    (D c0 cRes cHat rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hcRes : cRes <= D) (hrc : c0 <= cRes) (hcHat : cHat <= D)
    (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo < rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hne : u1 ≠ u2) :
    l1Four (fallbackJoint D c0 cHat rLo rHi u1) (fallbackJoint D c0 cHat rLo rHi u2) <
      l1Four (fallbackJoint D c0 cRes rLo rHi u1) (fallbackJoint D c0 cRes rLo rHi u2) ↔
      natDist cHat c0 < cRes - c0 := by
  rw [T1_6q_fallback_exact_l1 D c0 cHat rLo rHi u1 u2 hc0 hcHat hlo hhi (Nat.le_of_lt hr) hu1 hu2]
  rw [T1_6q_hard_cutoff_exact_l1 D c0 cRes rLo rHi u1 u2 hc0 hcRes hrc hlo hhi (Nat.le_of_lt hr) hu1 hu2]
  have hrpos : 0 < 2 * (rHi - rLo) := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hr)
  have hupos : 0 < natDist u1 u2 :=
    Nat.pos_of_ne_zero (fun h => hne ((natDist_eq_zero_iff u1 u2).mp h))
  constructor
  · intro h
    rcases Nat.lt_or_ge (natDist cHat c0) (cRes - c0) with hlt | hle
    · exact hlt
    · have hstep : 2 * (rHi - rLo) * (cRes - c0) <= 2 * (rHi - rLo) * natDist cHat c0 :=
        Nat.mul_le_mul_left _ hle
      have hbig : 2 * (rHi - rLo) * (cRes - c0) * natDist u1 u2 <=
          2 * (rHi - rLo) * natDist cHat c0 * natDist u1 u2 :=
        Nat.mul_le_mul_right _ hstep
      omega
  · intro hlt
    have hstep : 2 * (rHi - rLo) * natDist cHat c0 < 2 * (rHi - rLo) * (cRes - c0) :=
      Nat.mul_lt_mul_of_pos_left hlt hrpos
    exact Nat.mul_lt_mul_of_pos_right hstep hupos

/-! ### Part 3: BaselineMatch-Fallback Restoration (No Finite d_max Needed) & Pareto Dominance -/

/-- Theorem 11 (Heavy-Tail Zero-Leakage Restoration): BaselineMatch-Fallback (cFb = c0)
    restores exact joint L1 = 0 and exact uniform prior Bayes (total mass D^3 invariant in u)
    for ANY heavy-tailed unbounded overrun probabilities u1, u2 <= D (no finite d_max!). -/
theorem T1_6q_baseline_match_zero_l1_and_bayes
    (D c0 rLo rHi u1 u2 : Nat)
    (hc0 : c0 <= D) (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo <= rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) :
    l1Four (fallbackJoint D c0 c0 rLo rHi u1) (fallbackJoint D c0 c0 rLo rHi u2) = 0 ∧
    (∀ o, fallbackJoint D c0 c0 rLo rHi u1 o = fallbackJoint D c0 c0 rLo rHi u2 o) ∧
    (fallbackJoint D c0 c0 rLo rHi u1 ⟨0, by decide⟩ +
     fallbackJoint D c0 c0 rLo rHi u1 ⟨1, by decide⟩ +
     fallbackJoint D c0 c0 rLo rHi u1 ⟨2, by decide⟩ +
     fallbackJoint D c0 c0 rLo rHi u1 ⟨3, by decide⟩ = D * D * D) := by
  have hsel1 : fallbackSelectHi D c0 c0 u1 = D * c0 := by
    rw [fallbackSelectHi_eq_add D c0 c0 u1 (Nat.le_refl c0) hu1, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hsel2 : fallbackSelectHi D c0 c0 u2 = D * c0 := by
    rw [fallbackSelectHi_eq_add D c0 c0 u2 (Nat.le_refl c0) hu2, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hr2eq : fallbackEp2R2 D c0 c0 rLo rHi u1 = fallbackEp2R2 D c0 c0 rLo rHi u2 := by
    unfold fallbackEp2R2
    rw [hsel1, hsel2]
  refine ⟨?_, ?_, ?_⟩
  · rw [T1_6q_fallback_exact_l1 D c0 c0 rLo rHi u1 u2 hc0 hc0 hlo hhi hr hu1 hu2]
    have hz : natDist c0 c0 = 0 := (natDist_eq_zero_iff c0 c0).mpr rfl
    rw [hz, Nat.mul_zero, Nat.zero_mul]
  · intro o
    match o with
    | ⟨0, _⟩ => simp only [fallbackJoint, fallbackEp2R1, hr2eq]
    | ⟨1, _⟩ => simp only [fallbackJoint, hr2eq]
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  · exact T1_6q_fallback_mass_conservation D c0 c0 rLo rHi u1 hc0 hc0 hlo hhi hu1

/-- Theorem 12: Under BaselineMatch-Fallback (cFb = c0), Episode-2 Round-2 weight equals
    D * baseEp2R2(D, c0, rLo, rHi) for EVERY overrun rate u <= D (bandwidth is independent of u). -/
theorem T1_6q_baseline_match_bandwidth_independent_of_overrun
    (D c0 rLo rHi u : Nat) (hu : u <= D) :
    fallbackEp2R2 D c0 c0 rLo rHi u = D * baseEp2R2 D c0 rLo rHi := by
  have hsel : fallbackSelectHi D c0 c0 u = D * c0 := by
    rw [fallbackSelectHi_eq_add D c0 c0 u (Nat.le_refl c0) hu, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  unfold fallbackEp2R2 baseEp2R2
  rw [hsel]
  have hsub : D * D - D * c0 = D * (D - c0) := by
    rw [← Nat.mul_sub_left_distrib]
  rw [hsub]
  simp only [Nat.mul_add, Nat.mul_assoc]

/-- Amortized K-episode epoch cost (scaled by D^2) under BaselineMatch-Fallback
    with fixed deadline drain cost cDead: identical formula to FixedDeadline-Pad,
    except cDead can be ANY deadline B (even B << d_max, or when d_max = infinity!). -/
def baselineMatchEpochCost (D K c0 rLo rHi cDead : Nat) : Nat :=
  K * (D * D + baseEp2R2 D c0 rLo rHi) + D * cDead

/-- Theorem 13: BaselineMatch-Fallback strictly Pareto-dominates ObliviousRetry2
    on total amortized cost under heavy-tailed unbounded drains iff
    D * cDead < K * (D^2 - ((D - c0)*rLo + c0*rHi)). -/
theorem T1_6q_baseline_match_pareto_dominates_oblivious_iff
    (D K c0 rLo rHi cDead : Nat)
    (hc0 : c0 <= D) (hlo : rLo <= D) (hhi : rHi <= D) :
    baselineMatchEpochCost D K c0 rLo rHi cDead < obliviousEpochCost D K ↔
      D * cDead < K * (D * D - baseEp2R2 D c0 rLo rHi) := by
  have hle : baseEp2R2 D c0 rLo rHi <= D * D := by
    unfold baseEp2R2
    calc
      (D - c0) * rLo + c0 * rHi
        <= (D - c0) * D + c0 * D := Nat.add_le_add (Nat.mul_le_mul_left _ hlo) (Nat.mul_le_mul_left _ hhi)
      _ = ((D - c0) + c0) * D := by rw [← Nat.add_mul]
      _ = D * D := by rw [Nat.sub_add_cancel hc0]
  unfold baselineMatchEpochCost obliviousEpochCost
  have hdiff : K * (2 * (D * D)) = K * (D * D + baseEp2R2 D c0 rLo rHi) +
      K * (D * D - baseEp2R2 D c0 rLo rHi) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

/-- Theorem 14: Under heavy-tailed overrun (u1 > 0, u1 != u2, c0 < D, rLo < rHi),
    BaselineMatch-Fallback STRICTLY DOMINATES FailClosed-rHi on BOTH privacy (0 < L1)
    AND bandwidth (strictly lower Ep2 Round-2 weight). -/
theorem T1_6q_heavy_tail_dominance_over_fail_closed
    (D c0 rLo rHi u1 u2 : Nat)
    (hc0 : c0 < D) (hlo : rLo <= D) (hhi : rHi <= D) (hr : rLo < rHi)
    (hu1 : u1 <= D) (hu2 : u2 <= D) (hu1pos : 0 < u1) (hne : u1 ≠ u2) :
    l1Four (fallbackJoint D c0 c0 rLo rHi u1) (fallbackJoint D c0 c0 rLo rHi u2) <
      l1Four (fallbackJoint D c0 D rLo rHi u1) (fallbackJoint D c0 D rLo rHi u2) ∧
    fallbackEp2R2 D c0 c0 rLo rHi u1 < fallbackEp2R2 D c0 D rLo rHi u1 := by
  constructor
  · have hzero : l1Four (fallbackJoint D c0 c0 rLo rHi u1) (fallbackJoint D c0 c0 rLo rHi u2) = 0 :=
      (T1_6q_baseline_match_zero_l1_and_bayes D c0 rLo rHi u1 u2 (Nat.le_of_lt hc0) hlo hhi (Nat.le_of_lt hr) hu1 hu2).1
    rw [hzero, T1_6q_fail_closed_exact_l1 D c0 rLo rHi u1 u2 (Nat.le_of_lt hc0) hlo hhi (Nat.le_of_lt hr) hu1 hu2]
    have hupos : 0 < natDist u1 u2 :=
      Nat.pos_of_ne_zero (fun h => hne ((natDist_eq_zero_iff u1 u2).mp h))
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hr)) (Nat.sub_pos_of_lt hc0)) hupos
  · exact T1_6q_fail_closed_amplifies_hard_cutoff_bandwidth D c0 c0 rLo rHi u1 (Nat.le_of_lt hc0) hc0 hr hu1 hu1pos

/-! ### Part 4: Machine-Checked Counterexamples & Pareto Witness (Matching Grade R / Grade E) -/

/-- Theorem 15: Concrete counterexample (D=100, c0=20, cRes=90, cHat=35, rLo=15, rHi=95,
    u(A)=80, u(C)=10) exhibiting the Fail-Closed Amplification Paradox & exact ordering:
    - BaselineMatch-Fallback (cFb=20): L1 = 0
    - EstBaseline-Fallback   (cFb=35): L1 = 168,000 / 1,000,000 (0.168)
    - FailOpen-rLo           (cFb=0):  L1 = 224,000 / 1,000,000 (0.224)
    - HardCutoff-Drain       (cFb=90): L1 = 784,000 / 1,000,000 (0.784)
    - FailClosed-rHi         (cFb=100): L1 = 896,000 / 1,000,000 (0.896, +14.29% over HardCutoff!)
    - Bandwidth: Ep2R2(BaselineMatch, 80) = 310,000 < Ep2R2(HardCutoff, 80) = 758,000 < Ep2R2(FailClosed, 80) = 822,000. -/
theorem T1_6q_counterexample_fail_closed_amplification_and_ordering :
    l1Four (fallbackJoint 100 20 20 15 95 80) (fallbackJoint 100 20 20 15 95 10) = 0 ∧
    l1Four (fallbackJoint 100 20 35 15 95 80) (fallbackJoint 100 20 35 15 95 10) = 168000 ∧
    l1Four (fallbackJoint 100 20 0 15 95 80) (fallbackJoint 100 20 0 15 95 10) = 224000 ∧
    l1Four (fallbackJoint 100 20 90 15 95 80) (fallbackJoint 100 20 90 15 95 10) = 784000 ∧
    l1Four (fallbackJoint 100 20 100 15 95 80) (fallbackJoint 100 20 100 15 95 10) = 896000 ∧
    fallbackEp2R2 100 20 20 15 95 80 = 310000 ∧
    fallbackEp2R2 100 20 90 15 95 80 = 758000 ∧
    fallbackEp2R2 100 20 100 15 95 80 = 822000 ∧
    l1Four (fallbackJoint 100 20 90 15 95 80) (fallbackJoint 100 20 90 15 95 10) <
      l1Four (fallbackJoint 100 20 100 15 95 80) (fallbackJoint 100 20 100 15 95 10) ∧
    fallbackEp2R2 100 20 90 15 95 80 < fallbackEp2R2 100 20 100 15 95 80 := by
  decide

/-- Theorem 16: Concrete Pareto witness for BaselineMatch-Fallback under heavy-tailed
    unbounded drains (D=100, K=4, c0=20, rLo=15, rHi=95, cDead=40, u1=80, u2=10):
    exact joint L1 = 0 (without finite d_max), and 4-episode cost 56,400 (1.4100x/ep)
    strictly beats ObliviousRetry2 80,000 (2.0000x/ep) (-29.5% total amortized cost). -/
theorem T1_6q_witness_baseline_match_restoration_and_pareto :
    l1Four (fallbackJoint 100 20 20 15 95 80) (fallbackJoint 100 20 20 15 95 10) = 0 ∧
    baselineMatchEpochCost 100 4 20 15 95 40 = 56400 ∧
    obliviousEpochCost 100 4 = 80000 ∧
    baselineMatchEpochCost 100 4 20 15 95 40 < obliviousEpochCost 100 4 := by
  decide

end AC.HeavyTailFailClosed
