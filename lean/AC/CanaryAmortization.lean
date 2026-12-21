/-
  AC.CanaryAmortization — Theorem T1.6n: Exogenous Canary-Probe Amortization
  vs. Bursty Non-Stationary Drift Pareto Frontier (Closing RQ-C37-2).

  Synthesizes T1.6l (Non-Stationary Drift & Stale-Calibration Leakage) and
  T1.6m (Exogenous Canary-Probe Zero-Feedback Invariance):
    Running a fresh exogenous canary probe on every episode (K = 1) eliminates
    both estimator-feedback leakage (T1.6m) and drift staleness (T1.6l), but
    pays full canary probe overhead c_probe per episode. Amortizing a single
    canary probe across K >= 1 episodes reduces probe overhead to c_probe / K,
    but exposes the (K - j) unrefreshed post-drift episodes to bursty additive
    drift Delta >= 0 whenever the cached ceiling r_buf = min(D, q_max + m)
    has insufficient drift headroom m < Delta.

  Key machine-checked results (pure Lean 4 Nat arithmetic, no admitted goals,
  no postulated declarations):
  1.  T1_6n_buffered_mass_conservation
  2.  T1_6n_buffered_exact_l1
  3.  T1_6n_sufficient_headroom_zero_l1
  4.  T1_6n_overshoot_exact_l1
  5.  T1_6n_full_overflow_exact_l1
  6.  T1_6n_epoch_cumulative_l1_exact
  7.  T1_6n_unbuffered_zero_l1_iff
  8.  T1_6n_headroom_restoration_zero_l1_and_bayes
  9.  T1_6n_graceful_degradation_strict
  10. T1_6n_amortized_dominates_fresh_iff
  11. T1_6n_amortized_dominates_oblivious_iff
  12. T1_6n_pareto_double_dominance
  13. T1_6n_counterexample_unbuffered_and_underbuffered
  14. T1_6n_witness_pareto_frontier
-/

import AC.EstimatorFeedbackChannel

namespace AC.CanaryAmortization

open AC.GeneralProbTINI
open AC.BatchOblivious
open AC.FullCohortRetry
open AC.DecoyRetryEqualization
open AC.DriftDecoyEqualization
open AC.EstimatorFeedbackChannel

/-! ### Part 1: Headroom-Buffered Cached Ceiling & Single-Episode Kernel -/

/-- Cached equalization ceiling with secret-independent drift-headroom buffer m,
    clamped at D (the ObliviousRetry2 ceiling). -/
def bufferedCeiling (D qMax m : Nat) : Nat :=
  min D (qMax + m)

/-- Public Round-2 rate under cached ceiling rBuf and true timeout rate qTrue:
    decoy retries pad any qTrue <= rBuf up to exact rBuf; if qTrue > rBuf,
    negative decoys are impossible so the public rate overflows to qTrue. -/
def publicRound2Rate (rBuf qTrue : Nat) : Nat :=
  max rBuf qTrue

/-- Single-episode 2-outcome public round-count kernel on denominator D
    under cached ceiling rBuf and additive drift Delta >= 0. -/
def bufferedDriftKernel {S : Type} (D rBuf Delta : Nat) (p : S → Nat)
    (s : S) (o : CohortOutcome) : Nat :=
  let r := publicRound2Rate rBuf (p s + Delta)
  match o with
  | .L1 => D - r
  | .L2 => r

/-- Single-episode L1 divergence on denominator D between secrets s1 and s2
    under bufferedDriftKernel. -/
def singleEpL1 {S : Type} (D rBuf Delta : Nat) (p : S → Nat) (s1 s2 : S) : Nat :=
  l1Div cohortObs
    (bufferedDriftKernel D rBuf Delta p s1)
    (bufferedDriftKernel D rBuf Delta p s2)

/-- Episode-t drift schedule for a K-episode canary epoch with bursty additive
    drift Delta arriving at offset j (0 for t < j, Delta for t >= j). -/
def burstyDriftAt (j Delta t : Nat) : Nat :=
  if t < j then 0 else Delta

/-- Cumulative L1 divergence over episodes 0, 1, ..., n - 1 of a canary epoch. -/
def epochCumulativeL1 {S : Type} (D rBuf j Delta : Nat) (p : S → Nat)
    (s1 s2 : S) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      epochCumulativeL1 D rBuf j Delta p s1 s2 n +
      singleEpL1 D rBuf (burstyDriftAt j Delta n) p s1 s2

/-! ### Part 2: Exact Single-Episode Mass Conservation & L1 Characterization -/

/-- Theorem 1 (Mass Conservation): For every secret s with rBuf <= D and
    p s + Delta <= D, the buffered single-episode kernel sums to D. -/
theorem T1_6n_buffered_mass_conservation
    {S : Type} (D rBuf Delta : Nat) (p : S → Nat) (s : S)
    (hr : rBuf ≤ D) (hq : p s + Delta ≤ D) :
    (cohortObs.map (bufferedDriftKernel D rBuf Delta p s)).sum = D := by
  have hmax : publicRound2Rate rBuf (p s + Delta) ≤ D := by
    unfold publicRound2Rate
    omega
  simp only [cohortObs, List.map, List.sum_cons, List.sum_nil, bufferedDriftKernel]
  omega

/-- Helper: 2-outcome L1 distance between (D - a, a) and (D - b, b) is 2 * natDist a b. -/
private theorem l1_two_outcome_eq (D a b : Nat) (ha : a ≤ D) (hb : b ≤ D) :
    natDist (D - a) (D - b) + natDist a b = 2 * natDist a b := by
  unfold natDist
  omega

/-- Theorem 2 (Exact Single-Episode L1): Under cached ceiling rBuf <= D and
    additive drift Delta with p s1 + Delta <= D and p s2 + Delta <= D,
    the single-episode L1 divergence on denominator D is exactly
      2 * natDist (max rBuf (p s1 + Delta)) (max rBuf (p s2 + Delta)). -/
theorem T1_6n_buffered_exact_l1
    {S : Type} (D rBuf Delta : Nat) (p : S → Nat) (s1 s2 : S)
    (hr : rBuf ≤ D) (hq1 : p s1 + Delta ≤ D) (hq2 : p s2 + Delta ≤ D) :
    singleEpL1 D rBuf Delta p s1 s2 =
      2 * natDist (publicRound2Rate rBuf (p s1 + Delta))
                  (publicRound2Rate rBuf (p s2 + Delta)) := by
  unfold singleEpL1
  simp only [l1Div, cohortObs, sumList, List.foldr, Nat.add_zero, bufferedDriftKernel]
  have h1 : publicRound2Rate rBuf (p s1 + Delta) ≤ D := by
    unfold publicRound2Rate; omega
  have h2 : publicRound2Rate rBuf (p s2 + Delta) ≤ D := by
    unfold publicRound2Rate; omega
  exact l1_two_outcome_eq D _ _ h1 h2

/-- Theorem 3 (Sufficient Headroom Zero L1): When Delta <= m and qMax + m <= D
    with p s1 <= qMax and p s2 <= qMax, the single-episode L1 divergence is
    identically 0. -/
theorem T1_6n_sufficient_headroom_zero_l1
    {S : Type} (D qMax m Delta : Nat) (p : S → Nat) (s1 s2 : S)
    (hbuf : qMax + m ≤ D) (hp1 : p s1 ≤ qMax) (hp2 : p s2 ≤ qMax)
    (hdm : Delta ≤ m) :
    singleEpL1 D (bufferedCeiling D qMax m) Delta p s1 s2 = 0 := by
  have hr : bufferedCeiling D qMax m = qMax + m := by
    unfold bufferedCeiling; omega
  rw [hr, T1_6n_buffered_exact_l1 D (qMax + m) Delta p s1 s2 hbuf (by omega) (by omega)]
  unfold publicRound2Rate natDist
  omega

/-- Theorem 4 (Exact Overshoot L1): When Delta > m, qMax + Delta <= D,
    p s1 = qMax, and p s2 + Delta <= qMax + m, the single-episode L1 divergence
    equals 2 * (Delta - m) > 0, strictly proportional to the overshoot Delta - m. -/
theorem T1_6n_overshoot_exact_l1
    {S : Type} (D qMax m Delta : Nat) (p : S → Nat) (s1 s2 : S)
    (hd : qMax + Delta ≤ D) (hdm : m < Delta)
    (hp1 : p s1 = qMax) (hp2 : p s2 + Delta ≤ qMax + m) :
    singleEpL1 D (bufferedCeiling D qMax m) Delta p s1 s2 = 2 * (Delta - m) ∧
    0 < singleEpL1 D (bufferedCeiling D qMax m) Delta p s1 s2 := by
  have hr : bufferedCeiling D qMax m = qMax + m := by
    unfold bufferedCeiling; omega
  rw [hr, T1_6n_buffered_exact_l1 D (qMax + m) Delta p s1 s2 (by omega) (by omega) (by omega)]
  unfold publicRound2Rate natDist
  omega

/-- Theorem 5 (Full Overflow Exact L1): When both secrets overflow the buffered
    ceiling (p s1 + Delta >= rBuf and p s2 + Delta >= rBuf), the single-episode
    L1 divergence recovers the full unmasked cohort spread 2 * natDist (p s1) (p s2). -/
theorem T1_6n_full_overflow_exact_l1
    {S : Type} (D rBuf Delta : Nat) (p : S → Nat) (s1 s2 : S)
    (hr : rBuf ≤ D) (hq1 : p s1 + Delta ≤ D) (hq2 : p s2 + Delta ≤ D)
    (ho1 : rBuf ≤ p s1 + Delta) (ho2 : rBuf ≤ p s2 + Delta) :
    singleEpL1 D rBuf Delta p s1 s2 = 2 * natDist (p s1) (p s2) := by
  rw [T1_6n_buffered_exact_l1 D rBuf Delta p s1 s2 hr hq1 hq2]
  unfold publicRound2Rate natDist
  omega

/-! ### Part 3: Multi-Episode Canary-Amortization Staleness Window & Iff -/

/-- Helper: On any pre-drift episode (Delta = 0), if p s1 <= rBuf and p s2 <= rBuf,
    singleEpL1 is 0. -/
private theorem pre_drift_zero_l1
    {S : Type} (D rBuf : Nat) (p : S → Nat) (s1 s2 : S)
    (hr : rBuf ≤ D) (hp1 : p s1 ≤ rBuf) (hp2 : p s2 ≤ rBuf) :
    singleEpL1 D rBuf 0 p s1 s2 = 0 := by
  rw [T1_6n_buffered_exact_l1 D rBuf 0 p s1 s2 hr (by omega) (by omega)]
  unfold publicRound2Rate natDist
  omega

/-- Theorem 6 (Multi-Episode Cumulative L1 Exact Formula): Across a K-episode
    canary epoch with bursty additive drift Delta arriving at offset j <= K,
    all j pre-drift episodes have 0 L1 divergence and the cumulative epoch L1
    equals (K - j) * singleEpL1 D rBuf Delta p s1 s2. -/
theorem T1_6n_epoch_cumulative_l1_exact
    {S : Type} (D rBuf j Delta : Nat) (p : S → Nat) (s1 s2 : S)
    (hr : rBuf ≤ D) (hp1 : p s1 ≤ rBuf) (hp2 : p s2 ≤ rBuf) :
    ∀ K : Nat,
      epochCumulativeL1 D rBuf j Delta p s1 s2 K =
        (K - j) * singleEpL1 D rBuf Delta p s1 s2 := by
  intro K
  induction K with
  | zero =>
      simp [epochCumulativeL1]
  | succ n ih =>
      simp only [epochCumulativeL1, ih, burstyDriftAt]
      by_cases hlt : n < j
      · simp only [hlt, ↓reduceIte]
        rw [pre_drift_zero_l1 D rBuf p s1 s2 hr hp1 hp2, Nat.add_zero]
        have h1 : n - j = 0 := by omega
        have h2 : n + 1 - j = 0 := by omega
        rw [h1, h2]
      · simp only [hlt, ↓reduceIte]
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, Nat.succ_mul]

/-- Theorem 7 (Unbuffered Amortized Canary Zero-Leakage Iff): For an unbuffered
    amortized canary (m = 0, rBuf = qMax <= D) with bursty drift arriving at
    offset j = 1 (leaving K - 1 stale episodes, K >= 1) and p s1 = qMax >= p s2,
    the cumulative epoch L1 divergence is 0 IFF
      K = 1 (fresh canary) OR Delta = 0 (no drift) OR p s1 = p s2 (homogeneous). -/
theorem T1_6n_unbuffered_zero_l1_iff
    {S : Type} (D qMax Delta K : Nat) (p : S → Nat) (s1 s2 : S)
    (hK : 1 ≤ K) (hq : qMax + Delta ≤ D)
    (hp1 : p s1 = qMax) (hp2 : p s2 ≤ qMax) :
    epochCumulativeL1 D (bufferedCeiling D qMax 0) 1 Delta p s1 s2 K = 0 ↔
      (K = 1 ∨ Delta = 0 ∨ p s1 = p s2) := by
  have hr : bufferedCeiling D qMax 0 = qMax := by
    unfold bufferedCeiling; omega
  rw [hr, T1_6n_epoch_cumulative_l1_exact D qMax 1 Delta p s1 s2
        (by omega) (by omega) (by omega) K]
  rw [T1_6n_buffered_exact_l1 D qMax Delta p s1 s2 (by omega) (by omega) (by omega)]
  unfold publicRound2Rate natDist
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with hK0 | hL0
    · left; omega
    · right
      have hdiff : max qMax (p s1 + Delta) = max qMax (p s2 + Delta) := by omega
      by_cases hD0 : Delta = 0
      · left; exact hD0
      · right; omega
  · intro h
    rcases h with rfl | rfl | heq
    · simp
    · have h0 : max qMax (p s1 + 0) = qMax := by omega
      have h1 : max qMax (p s2 + 0) = qMax := by omega
      rw [h0, h1]
      simp
    · rw [heq]; simp

/-! ### Part 4: Headroom-Buffered Restoration & Graceful Degradation -/

/-- Helper: scaling a nonnegative function by a constant c scales maxList by c. -/
private theorem maxList_mul_const {S : Type} (xs : List S) (f : S → Nat) (c : Nat) :
    maxList xs (fun s => f s * c) = maxList xs f * c := by
  induction xs with
  | nil => simp [maxList]
  | cons x xs ih =>
      simp only [maxList, List.foldr] at ih ⊢
      rw [ih]
      simp only [Nat.max]
      by_cases h : f x ≤ List.foldr (fun x acc => max (f x) acc) 0 xs
      · have hmul : f x * c ≤ List.foldr (fun x acc => max (f x) acc) 0 xs * c :=
          Nat.mul_le_mul_right c h
        rw [Nat.max_eq_right h, Nat.max_eq_right hmul]
      · have hgt : List.foldr (fun x acc => max (f x) acc) 0 xs ≤ f x := by omega
        have hmul : List.foldr (fun x acc => max (f x) acc) 0 xs * c ≤ f x * c :=
          Nat.mul_le_mul_right c hgt
        rw [Nat.max_eq_left hgt, Nat.max_eq_left hmul]

/-- Theorem 8 (Headroom-Buffered Restoration — T1.6n): Setting headroom
    m >= Delta (with qMax + m <= D) restores BOTH exact zero cumulative L1
    across all K episodes AND exact prior Bayes success mass
    maxList secrets prior * D (25.0% under a uniform 4-secret prior) on every
    episode t < K without per-episode canary probing. -/
theorem T1_6n_headroom_restoration_zero_l1_and_bayes
    {S : Type} (D qMax m j Delta K : Nat) (p : S → Nat)
    (secrets : List S) (prior : S → Nat)
    (hbuf : qMax + m ≤ D) (hdm : Delta ≤ m)
    (hpAll : ∀ s, p s ≤ qMax) :
    (∀ s1 s2, epochCumulativeL1 D (bufferedCeiling D qMax m) j Delta p s1 s2 K = 0) ∧
    (∀ t, bayesSuccessMass secrets cohortObs prior
            (bufferedDriftKernel D (bufferedCeiling D qMax m) (burstyDriftAt j Delta t) p) =
          maxList secrets prior * D) := by
  have hr : bufferedCeiling D qMax m = qMax + m := by
    unfold bufferedCeiling; omega
  constructor
  · intro s1 s2
    rw [hr, T1_6n_epoch_cumulative_l1_exact D (qMax + m) j Delta p s1 s2
          hbuf (by have := hpAll s1; omega) (by have := hpAll s2; omega) K]
    have hz : singleEpL1 D (qMax + m) Delta p s1 s2 = 0 := by
      have := T1_6n_sufficient_headroom_zero_l1 D qMax m Delta p s1 s2
                hbuf (hpAll s1) (hpAll s2) hdm
      rwa [hr] at this
    rw [hz, Nat.mul_zero]
  · intro t
    rw [hr]
    have hconst : ∀ s o,
        bufferedDriftKernel D (qMax + m) (burstyDriftAt j Delta t) p s o =
          match o with | .L1 => D - (qMax + m) | .L2 => qMax + m := by
      intro s o
      have hps := hpAll s
      have hdt : burstyDriftAt j Delta t ≤ m := by
        unfold burstyDriftAt; split <;> omega
      have hrate : publicRound2Rate (qMax + m) (p s + burstyDriftAt j Delta t) = qMax + m := by
        unfold publicRound2Rate; omega
      simp only [bufferedDriftKernel, hrate]
    simp only [bayesSuccessMass, cohortObs, sumList, List.foldr, Nat.add_zero]
    have hL1 :
        maxList secrets (fun s => prior s *
          bufferedDriftKernel D (qMax + m) (burstyDriftAt j Delta t) p s .L1) =
        maxList secrets prior * (D - (qMax + m)) := by
      have heq : (fun s => prior s *
          bufferedDriftKernel D (qMax + m) (burstyDriftAt j Delta t) p s .L1) =
        (fun s => prior s * (D - (qMax + m))) := by
        funext s; rw [hconst s .L1]
      rw [heq, maxList_mul_const]
    have hL2 :
        maxList secrets (fun s => prior s *
          bufferedDriftKernel D (qMax + m) (burstyDriftAt j Delta t) p s .L2) =
        maxList secrets prior * (qMax + m) := by
      have heq : (fun s => prior s *
          bufferedDriftKernel D (qMax + m) (burstyDriftAt j Delta t) p s .L2) =
        (fun s => prior s * (qMax + m)) := by
        funext s; rw [hconst s .L2]
      rw [heq, maxList_mul_const]
    rw [hL1, hL2, ← Nat.mul_add, Nat.sub_add_cancel hbuf]

/-- Theorem 9 (Graceful Degradation): Partial headroom (0 < m < Delta) with
    p s1 = qMax and p s2 + Delta <= qMax strictly reduces single-episode L1
    by exactly 2 * m (and epoch L1 by exactly (K - j) * (2 * m)) compared to
    unbuffered amortization (m = 0). -/
theorem T1_6n_graceful_degradation_strict
    {S : Type} (D qMax m j Delta K : Nat) (p : S → Nat) (s1 s2 : S)
    (hd : qMax + Delta ≤ D) (hm0 : 0 < m) (hmd : m < Delta)
    (hj : j < K) (hp1 : p s1 = qMax) (hp2 : p s2 + Delta ≤ qMax) :
    singleEpL1 D (bufferedCeiling D qMax m) Delta p s1 s2 + 2 * m =
      singleEpL1 D (bufferedCeiling D qMax 0) Delta p s1 s2 ∧
    epochCumulativeL1 D (bufferedCeiling D qMax m) j Delta p s1 s2 K <
      epochCumulativeL1 D (bufferedCeiling D qMax 0) j Delta p s1 s2 K := by
  have hrm : bufferedCeiling D qMax m = qMax + m := by
    unfold bufferedCeiling; omega
  have hr0 : bufferedCeiling D qMax 0 = qMax := by
    unfold bufferedCeiling; omega
  have hsm : singleEpL1 D (qMax + m) Delta p s1 s2 = 2 * (Delta - m) := by
    have h := (T1_6n_overshoot_exact_l1 D qMax m Delta p s1 s2 hd hmd hp1 (by omega)).1
    rwa [hrm] at h
  have hs0 : singleEpL1 D qMax Delta p s1 s2 = 2 * Delta := by
    have h := (T1_6n_overshoot_exact_l1 D qMax 0 Delta p s1 s2 hd (by omega) hp1 (by omega)).1
    rw [hr0, Nat.sub_zero] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [hrm, hr0, hsm, hs0]; omega
  · rw [hrm, hr0,
        T1_6n_epoch_cumulative_l1_exact D (qMax + m) j Delta p s1 s2
          (by omega) (by omega) (by omega) K,
        T1_6n_epoch_cumulative_l1_exact D qMax j Delta p s1 s2
          (by omega) (by omega) (by omega) K,
        hsm, hs0]
    have hlt : 2 * (Delta - m) < 2 * Delta := by omega
    have hpos : 0 < K - j := by omega
    exact Nat.mul_lt_mul_of_pos_left hlt hpos

/-! ### Part 5: Exact Privacy-Bandwidth-Probe Pareto Dominance Frontier -/

/-- Total K-episode cost (in exact Nat units on denominator D per episode) of
    Amortized-Buffered(K, m): K episodes at bandwidth (D + qMax + m) plus 1 probe. -/
def amortizedTotalCostK (D qMax m K cProbe : Nat) : Nat :=
  K * (D + qMax + m) + cProbe

/-- Total K-episode cost of FreshCanary(K = 1): K episodes at bandwidth (D + qMax)
    plus K fresh canary probes (even under the favorable stationary-baseline ceiling). -/
def freshCanaryTotalCostK (D qMax K cProbe : Nat) : Nat :=
  K * (D + qMax + cProbe)

/-- Total K-episode cost of ObliviousRetry2: K episodes at fixed 2 * D bandwidth,
    zero canary probes. -/
def obliviousRetry2TotalCostK (D K : Nat) : Nat :=
  K * (2 * D)

/-- Theorem 10 (Dominates FreshCanary Iff): Amortized-Buffered(K, m) has strictly
    lower total amortized cost than FreshCanary(K = 1) IFF K * m < (K - 1) * cProbe. -/
theorem T1_6n_amortized_dominates_fresh_iff
    (D qMax m K cProbe : Nat) (hK : 1 ≤ K) :
    amortizedTotalCostK D qMax m K cProbe < freshCanaryTotalCostK D qMax K cProbe ↔
      K * m < (K - 1) * cProbe := by
  unfold amortizedTotalCostK freshCanaryTotalCostK
  have hsub : (K - 1) * cProbe + cProbe = K * cProbe := by
    have h1 : (K - 1) + 1 = K := by omega
    calc
      (K - 1) * cProbe + cProbe = ((K - 1) + 1) * cProbe := by rw [Nat.add_mul, Nat.one_mul]
      _ = K * cProbe := by rw [h1]
  have hmul1 : K * (D + qMax + m) = K * (D + qMax) + K * m := by
    rw [Nat.mul_add]
  have hmul2 : K * (D + qMax + cProbe) = K * (D + qMax) + K * cProbe := by
    rw [Nat.mul_add]
  rw [hmul1, hmul2, ← hsub]
  omega

/-- Theorem 11 (Dominates ObliviousRetry2 Iff): Amortized-Buffered(K, m) has
    strictly lower total amortized cost than ObliviousRetry2 IFF
    K * (qMax + m) + cProbe < K * D. -/
theorem T1_6n_amortized_dominates_oblivious_iff
    (D qMax m K cProbe : Nat) :
    amortizedTotalCostK D qMax m K cProbe < obliviousRetry2TotalCostK D K ↔
      K * (qMax + m) + cProbe < K * D := by
  unfold amortizedTotalCostK obliviousRetry2TotalCostK
  have h1 : K * (D + qMax + m) = K * D + K * (qMax + m) := by
    have : D + qMax + m = D + (qMax + m) := by omega
    rw [this, Nat.mul_add]
  have h2 : K * (2 * D) = K * D + K * D := by
    have : 2 * D = D + D := by omega
    rw [this, Nat.mul_add]
  rw [h1, h2]
  omega

/-- Theorem 12 (Exact Privacy-Bandwidth-Probe Double Pareto Dominance):
    Whenever headroom covers drift (m >= Delta, qMax + m <= D),
    K * m < (K - 1) * cProbe, and K * (qMax + m) + cProbe < K * D,
    Amortized-Buffered(K, m) simultaneously achieves:
      (a) exact L1 = 0 across all K episodes,
      (b) strictly lower total cost than FreshCanary(K = 1), AND
      (c) strictly lower total cost than ObliviousRetry2. -/
theorem T1_6n_pareto_double_dominance
    {S : Type} (D qMax m j Delta K cProbe : Nat) (p : S → Nat)
    (hK : 1 ≤ K) (hbuf : qMax + m ≤ D) (hdm : Delta ≤ m)
    (hpAll : ∀ s, p s ≤ qMax)
    (hFresh : K * m < (K - 1) * cProbe)
    (hObliv : K * (qMax + m) + cProbe < K * D) :
    (∀ s1 s2, epochCumulativeL1 D (bufferedCeiling D qMax m) j Delta p s1 s2 K = 0) ∧
    amortizedTotalCostK D qMax m K cProbe < freshCanaryTotalCostK D qMax K cProbe ∧
    amortizedTotalCostK D qMax m K cProbe < obliviousRetry2TotalCostK D K := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 s2
    exact (T1_6n_headroom_restoration_zero_l1_and_bayes D qMax m j Delta K p [] (fun _ => 1)
            hbuf hdm hpAll).1 s1 s2
  · exact (T1_6n_amortized_dominates_fresh_iff D qMax m K cProbe hK).mpr hFresh
  · exact (T1_6n_amortized_dominates_oblivious_iff D qMax m K cProbe).mpr hObliv

/-! ### Part 6: Concrete 4-Secret Counterexamples & Pareto Frontier Witness -/

/-- Four-secret cohort baseline timeout rates on D = 100:
    high-latency secrets 0, 1 (A, B) at 40/100; low-latency secrets 2, 3 (C, D) at 4/100. -/
def canaryP (s : Nat) : Nat :=
  if s < 2 then 40 else 4

/-- Theorem 13 (Concrete Counterexample & Graceful Degradation Witness):
    For D = 100, qMax = 40, canaryP = [40, 40, 4, 4], bursty drift Delta = 36
    arriving at offset j = 1 in a K = 4 epoch:
      - Unbuffered (m = 0): single-ep L1 = 72, 4-ep cumulative L1 = 216.
      - Underbuffered (m = 18): single-ep L1 = 36, 4-ep cumulative L1 = 108
        (exact 50% graceful degradation).
      - Buffered (m = 36): exact 4-ep cumulative L1 = 0. -/
theorem T1_6n_counterexample_unbuffered_and_underbuffered :
    singleEpL1 100 (bufferedCeiling 100 40 0) 36 canaryP (0 : Nat) (2 : Nat) = 72 ∧
    epochCumulativeL1 100 (bufferedCeiling 100 40 0) 1 36 canaryP (0 : Nat) (2 : Nat) 4 = 216 ∧
    singleEpL1 100 (bufferedCeiling 100 40 18) 36 canaryP (0 : Nat) (2 : Nat) = 36 ∧
    epochCumulativeL1 100 (bufferedCeiling 100 40 18) 1 36 canaryP (0 : Nat) (2 : Nat) 4 = 108 ∧
    epochCumulativeL1 100 (bufferedCeiling 100 40 36) 1 36 canaryP (0 : Nat) (2 : Nat) 4 = 0 := by
  decide

/-- Theorem 14 (Concrete Double Pareto Dominance Witness):
    With D = 100, qMax = 40, Delta = 36, m = 36, K = 4, cProbe = 52:
      - Amortized-Buffered(K=4, m=36) achieves exact 0 epoch L1 and exact 25%
        uniform-prior Bayes mass (100 out of 400 per episode),
      - Total 4-episode cost is 756 (1.890x/ep), strictly below BOTH
        FreshCanary(K=1) = 768 (1.920x/ep stationary; 2.190x/ep under drift)
        AND ObliviousRetry2 = 800 (2.000x/ep). -/
theorem T1_6n_witness_pareto_frontier :
    amortizedTotalCostK 100 40 36 4 52 = 756 ∧
    freshCanaryTotalCostK 100 40 4 52 = 768 ∧
    obliviousRetry2TotalCostK 100 4 = 800 ∧
    amortizedTotalCostK 100 40 36 4 52 < freshCanaryTotalCostK 100 40 4 52 ∧
    amortizedTotalCostK 100 40 36 4 52 < obliviousRetry2TotalCostK 100 4 ∧
    bayesSuccessMass S4 cohortObs prior4
      (bufferedDriftKernel 100 (bufferedCeiling 100 40 36) 36 canaryP) = 100 := by
  decide

end AC.CanaryAmortization
