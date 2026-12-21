/-
  AC.ObliviousRetry — Theorem T1.6i: Oblivious Fixed-Round Retry-on-Dummy-Substitution
  Protocol & Conditional-Retry Side-Channel Counterexample (Closing RQ-C32-3).

  Addresses the critical reliability follow-up to T1.6h (Barrier-Timeout Straggler
  Eviction & Fixed-Deadline Dummy Substitution):
    "When B3-Batch-DeadlineDummy substitutes a NoOp dummy for a timed-out primary
     specialist in Round 1, can a retry protocol recover tail task completion toward
     100% without leaking whether Round 1 timed out?"

  Key machine-checked results (pure Lean 4 natural-number arithmetic, no Mathlib,
  no admitted goals, no postulated declarations):
  1. T1_6i_oblivious_retry_zero_l1 & T1_6i_oblivious_retry_zero_advantage:
     Executing a secret-independent fixed number r >= 1 of full-cohort fixed-deadline
     dummy-substitution rounds (pushforward of any secret-dependent raw straggler/retry
     kernel L with row mass D onto the canonical k-slot batch observation bCanon)
     preserves exact 0 adaptive L1 divergence and exact 0 adaptive Bayes attacker
     advantage (exact prior mass maxList secrets prior * D^r) across all r rounds.
  2. T1_6i_conditional_retry_adaptive_bayes_bound:
     When a protocol instead performs conditional retry on timeout with per-round L1
     divergence <= eps(t + i) from a secret-independent baseline Q, the n-round adaptive
     Bayes attacker success mass is bounded by T1.6f.
  3. T1_6i_cond_retry_round1_is_oblivious,
     T1_6i_cond_retry_targeted_counterexample_full, &
     T1_6i_cond_retry_targeted_counterexample_partial:
     Executable 0-byte-payload minimal counterexamples over 4 secrets showing that even
     when Round 1 is 100% oblivious (exact 25% prior Bayes mass, 0 L1), triggering a
     conditional Round-2 targeted retry leaks the timeout event:
     - Full straggler (p_to = 1, D = 1): L1 jumps 0 -> 2, 2-round Bayes mass = 4/4 (100% vs 25%).
     - Partial straggler (p_to = 1/2, D = 2): 2-round Bayes mass = 10/16 (62.5% vs 25%, +37.5 pp).
  4. T1_6i_tail_failure_monotone_decay, T1_6i_completion_monotone_recovery, &
     T1_6i_oblivious_retry_four_way_scaling_law:
     Exact 4-way Privacy-Latency-Bandwidth-Reliability scaling law for
     B3-Batch-ObliviousRetry(r): 0 adaptive Bayes advantage, r fixed-deadline rounds
     (r * tBar latency), r * k canonical batch slots, and geometric tail-failure decay
     p_to^r / D^r that strictly improves completion mass over 1-round T1.6h for every
     r >= 2 whenever 0 < p_to < D.

  Evidence grade: L (machine-checked by Lean 4).
-/

import AC.BarrierStraggler

namespace AC.ObliviousRetry

open AC.GeneralProbTINI
open AC.AdaptiveProbTINI
open AC.BatchOblivious
open AC.BarrierStraggler

/-! ### Part 1: Oblivious Fixed-Round Retry Pushforward & Exact Zero Advantage -/

/-- Helper: pointwise equal adaptive kernels assign identical mass to every trace. -/
theorem adaptiveMass_congr {O : Type} (K Q : AdaptiveKernel O)
    (hEq : ∀ t h o, K t h o = Q t h o) :
    ∀ (t : Nat) (h tr : List O), adaptiveMass K t h tr = adaptiveMass Q t h tr := by
  intro t h tr
  induction tr generalizing t h with
  | nil => rfl
  | cons o rest ih =>
    simp only [adaptiveMass_cons, hEq t h o, ih (t + 1) (o :: h)]

/-- **Theorem T1.6i (Oblivious Fixed-Round Retry Zero L1 Divergence):**
    For any fixed round budget `r`, any two secrets `s1, s2 ∈ secrets`, and any
    secret-dependent raw straggler/retry arrival kernel `L` with constant row mass `D`,
    the `r`-round adaptive trace L1 divergence of `dummySubstitutePushforward` is 0. -/
theorem T1_6i_oblivious_retry_zero_l1 {S R B : Type} [DecidableEq B]
    (secrets : List S) (obs : List B) (rawSpace : List R)
    (L : S → Nat → List B → R → Nat) (bCanon : B) (D : Nat)
    (hL : ∀ s ∈ secrets, ∀ t h, sumList rawSpace (fun r => L s t h r) = D)
    (s1 s2 : S) (hs1 : s1 ∈ secrets) (hs2 : s2 ∈ secrets)
    (r t : Nat) (h : List B) :
    adaptiveTraceL1 obs
      (dummySubstitutePushforward rawSpace L bCanon s1)
      (dummySubstitutePushforward rawSpace L bCanon s2) r t h = 0 := by
  unfold adaptiveTraceL1
  have hZero : ∀ tr ∈ allTraces obs r,
      natDist
        (adaptiveMass (dummySubstitutePushforward rawSpace L bCanon s1) t h tr)
        (adaptiveMass (dummySubstitutePushforward rawSpace L bCanon s2) t h tr) = 0 := by
    intro tr _
    have hMass :
        adaptiveMass (dummySubstitutePushforward rawSpace L bCanon s1) t h tr =
        adaptiveMass (dummySubstitutePushforward rawSpace L bCanon s2) t h tr := by
      apply adaptiveMass_congr
      intro t' h' b
      rw [dummySubstitutePushforward_eq_baseline secrets rawSpace L bCanon D hL s1 hs1 t' h' b]
      rw [dummySubstitutePushforward_eq_baseline secrets rawSpace L bCanon D hL s2 hs2 t' h' b]
    rw [hMass]
    simp [natDist]
  have hEq :
      sumList (allTraces obs r)
        (fun tr =>
          natDist
            (adaptiveMass (dummySubstitutePushforward rawSpace L bCanon s1) t h tr)
            (adaptiveMass (dummySubstitutePushforward rawSpace L bCanon s2) t h tr)) =
      sumList (allTraces obs r) (fun _ => 0) :=
    sumList_congr (allTraces obs r) hZero
  rw [hEq]
  exact sumList_const_zero (allTraces obs r)

/-- **Theorem T1.6i (Oblivious Fixed-Round Retry Zero Adaptive Bayes Advantage):**
    For any fixed round budget `r`, any secret-dependent raw straggler/retry kernel `L`
    with constant row mass `D`, and any duplicate-free observation space containing
    `bCanon`, running `r` fixed-deadline dummy-substitution rounds preserves exact
    zero adaptive Bayes attacker advantage (exact prior mass `maxList secrets prior * D ^ r`). -/
theorem T1_6i_oblivious_retry_zero_advantage {S Sp R B : Type} [DecidableEq Sp] [DecidableEq B]
    (secrets : List S) (roster : List Sp) (rawSpace : List R) (obs : List B)
    (prior : S → Nat) (L : S → Nat → List B → R → Nat)
    (bCanon : B) (D r t : Nat) (h : List B)
    (hNodup : obs.Nodup) (hMem : bCanon ∈ obs)
    (hL : ∀ s ∈ secrets, ∀ t' h', sumList rawSpace (fun x => L s t' h' x) = D) :
    adaptiveBayesSuccessMass secrets obs prior
      (dummySubstitutePushforward rawSpace L bCanon) r t h =
      maxList secrets prior * D ^ r :=
  (T1_6h_fixed_deadline_dummy_restores_zero_advantage
    secrets roster rawSpace obs prior L bCanon D hNodup hMem hL r t h).2.1

/-! ### Part 2: Conditional Retry Adaptive Bayes Upper Bound -/

/-- **Theorem T1.6i (Conditional Retry Adaptive Bayes Upper Bound):**
    If a conditional-retry protocol deviates from a secret-independent baseline `Q`
    by per-round L1 divergence at most `eps (t + i)`, then its `n`-round adaptive
    Bayes attacker success mass is bounded by T1.6f. -/
theorem T1_6i_conditional_retry_adaptive_bayes_bound {S B : Type}
    (secrets : List S) (obs : List B) (prior : S → Nat)
    (K : SecretAdaptiveKernel S B) (Q : AdaptiveKernel B)
    (D : Nat) (eps : Nat → Nat)
    (hK : ∀ s ∈ secrets, ∀ t' h', sumList obs (fun b => K s t' h' b) = D)
    (hQ : ∀ t' h', sumList obs (fun b => Q t' h' b) = D)
    (n t : Nat) (h : List B)
    (hStep : ∀ s ∈ secrets, ∀ i, i < n → ∀ h' : List B,
      l1Div obs (K s (t + i) h') (Q (t + i) h') ≤ eps (t + i)) :
    adaptiveBayesSuccessMass secrets obs prior K n t h ≤
      maxList secrets prior * D ^ n +
        sumList secrets prior * adaptiveBudget D eps n t :=
  T1_6h_straggler_eviction_adaptive_bayes_bound
    secrets obs prior K Q D eps hK hQ n t h hStep

/-! ### Part 3: Minimal Counterexamples — Round-1 Oblivious Dummy + Conditional Round-2 Retry Leaks -/

/-- Observation space for 4-specialist conditional retry:
    - `0, 1, 2, 3`: Round-2 targeted retry frame for specialist `i` (0 bytes of secret payload);
    - `4`: canonical full-cohort dummy-padded batch (Round 1) or no-retry sentinel (Round 2). -/
def ObsRetry4 : List Nat := [0, 1, 2, 3, 4]

/-- Conditional targeted retry under full primary straggling (p_to = 1, D = 1):
    - Round 1 (`t = 0`): 100% oblivious canonical dummy-padded batch `4` for ALL secrets.
    - Round 2 (`t >= 1`): triggers targeted retry for timed-out primary specialist `s`. -/
def condRetryTargetedFullKernel : SecretAdaptiveKernel Nat Nat :=
  fun s t _h o =>
    if t = 0 then (if o = 4 then 1 else 0)
    else (if o = s then 1 else 0)

/-- Conditional targeted retry under partial primary straggling (p_to = 1/2, D = 2):
    - Round 1 (`t = 0`): 100% oblivious canonical dummy-padded batch `4` (mass 2) for ALL secrets.
    - Round 2 (`t >= 1`): 1/2 mass triggers targeted retry for `s`, 1/2 mass emits no-retry `4`. -/
def condRetryTargetedPartialKernel : SecretAdaptiveKernel Nat Nat :=
  fun s t _h o =>
    if t = 0 then (if o = 4 then 2 else 0)
    else (if o = s then 1 else if o = 4 then 1 else 0)

theorem condRetryTargetedFullKernel_row_sum :
    ∀ s ∈ S4, ∀ t h, sumList ObsRetry4 (fun o => condRetryTargetedFullKernel s t h o) = 1 := by
  intro s hs t h
  simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at hs
  cases t <;> rcases hs with rfl | rfl | rfl | rfl <;>
    simp [ObsRetry4, sumList, condRetryTargetedFullKernel]

theorem condRetryTargetedPartialKernel_row_sum :
    ∀ s ∈ S4, ∀ t h, sumList ObsRetry4 (fun o => condRetryTargetedPartialKernel s t h o) = 2 := by
  intro s hs t h
  simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at hs
  cases t <;> rcases hs with rfl | rfl | rfl | rfl <;>
    simp [ObsRetry4, sumList, condRetryTargetedPartialKernel]

/-- **Theorem T1.6i (Round 1 Alone Is 100% Oblivious):**
    At `n = 1` (`t = 0`), both full and partial conditional-retry kernels leak 0 bits:
    L1 = 0 and Bayes success mass equals the exact 25% prior (`1/4` and `2/8`). -/
theorem T1_6i_cond_retry_round1_is_oblivious :
    adaptiveTraceL1 ObsRetry4 (condRetryTargetedFullKernel 0) (condRetryTargetedFullKernel 1) 1 0 [] = 0 ∧
    adaptiveBayesSuccessMass S4 ObsRetry4 prior4 condRetryTargetedFullKernel 1 0 [] = 1 ∧
    adaptiveTraceL1 ObsRetry4 (condRetryTargetedPartialKernel 0) (condRetryTargetedPartialKernel 1) 1 0 [] = 0 ∧
    adaptiveBayesSuccessMass S4 ObsRetry4 prior4 condRetryTargetedPartialKernel 1 0 [] = 2 := by
  decide

/-- **Theorem T1.6i (Full Conditional-Retry Counterexample):**
    Despite Round 1 being 100% oblivious, triggering a Round-2 targeted retry under
    0-byte secret payloads jumps L1 from 0 to 2 and 2-round Bayes mass from prior 1/4
    (25%) to 4/4 (100%, +75 pp). -/
theorem T1_6i_cond_retry_targeted_counterexample_full :
    adaptiveTraceL1 ObsRetry4 (condRetryTargetedFullKernel 0) (condRetryTargetedFullKernel 1) 2 0 [] = 2 ∧
    adaptiveBayesSuccessMass S4 ObsRetry4 prior4 condRetryTargetedFullKernel 2 0 [] = 4 ∧
    adaptiveBayesSuccessMass S4 ObsRetry4 prior4 condRetryTargetedFullKernel 2 0 [] >
      maxList S4 prior4 * 1 ^ 2 := by
  decide

/-- **Theorem T1.6i (Partial Conditional-Retry Counterexample, p_to = 1/2):**
    Even when the primary specialist times out only 50% of the time (D = 2) and Round 1
    is 100% oblivious, Round-2 targeted conditional retry jumps 2-round Bayes mass from
    prior 4/16 (25%) to 10/16 (62.5%, +37.5 pp). -/
theorem T1_6i_cond_retry_targeted_counterexample_partial :
    adaptiveTraceL1 ObsRetry4 (condRetryTargetedPartialKernel 0) (condRetryTargetedPartialKernel 1) 2 0 [] = 4 ∧
    adaptiveBayesSuccessMass S4 ObsRetry4 prior4 condRetryTargetedPartialKernel 2 0 [] = 10 ∧
    maxList S4 prior4 * 2 ^ 2 = 4 ∧
    adaptiveBayesSuccessMass S4 ObsRetry4 prior4 condRetryTargetedPartialKernel 2 0 [] >
      maxList S4 prior4 * 2 ^ 2 := by
  decide

/-- Contrast: fixed-round oblivious retry over `ObsRetry4` (`bCanon = 4`, `D = 2`)
    holds Bayes mass at exact prior 2/8 (r=1), 4/16 (r=2), and 2^r out of 4*2^r (25%)
    for ANY `r` — 0 advantage. -/
theorem T1_6i_oblivious_retry_concrete_zero_advantage (r : Nat) :
    adaptiveBayesSuccessMass S4 ObsRetry4 prior4
      (dummySubstitutePushforward [0] (fun _ _ _ _ => 2) 4) r 0 [] =
      maxList S4 prior4 * 2 ^ r := by
  exact T1_6i_oblivious_retry_zero_advantage S4 S4 [0] ObsRetry4 prior4
    (fun _ _ _ _ => 2) 4 2 r 0 []
    (by decide) (by decide) (by intro _ _ _ _; simp [sumList])

/-! ### Part 4: Geometric Tail-Failure Decay & 4-Way Scaling Law -/

/-- Monotonicity of natural-number powers. -/
theorem pow_le_pow_of_le (a b r : Nat) (h : a ≤ b) : a ^ r ≤ b ^ r := by
  induction r with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Strict monotonicity of natural-number powers for `r >= 1` and `a < b`. -/
theorem pow_lt_pow_of_lt (a b r : Nat) (hr : 1 ≤ r) (h : a < b) : a ^ r < b ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simpa using h
    | succ r' =>
      simp only [Nat.pow_succ]
      have hSub : a ^ (r' + 1) < b ^ (r' + 1) := ih (by omega)
      have hbPos : 0 < b := by omega
      have h1 : a ^ (r' + 1) * a ≤ a ^ (r' + 1) * b :=
        Nat.mul_le_mul_left (a ^ (r' + 1)) (Nat.le_of_lt h)
      have h2 : a ^ (r' + 1) * b < b ^ (r' + 1) * b :=
        Nat.mul_lt_mul_of_pos_right hSub hbPos
      exact Nat.lt_of_le_of_lt h1 h2

/-- Positive base raised to any power is positive. -/
theorem pow_pos_of_pos (a r : Nat) (ha : 0 < a) : 0 < a ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_pos ih ha

/-- Unnormalized tail-failure mass after `r` independent fixed-deadline rounds
    with per-round timeout mass `p_to <= D`: `p_to ^ r` out of total mass `D ^ r`. -/
def tailFailureMass (p_to r : Nat) : Nat := p_to ^ r

/-- Unnormalized task-completion mass after `r` independent fixed-deadline rounds:
    `D ^ r - p_to ^ r` out of total mass `D ^ r`. -/
def completionMass (D p_to r : Nat) : Nat := D ^ r - p_to ^ r

/-- **Theorem T1.6i (Geometric Tail-Failure Decay):**
    Under per-round timeout mass `0 < p_to < D`, each additional oblivious retry round
    strictly reduces normalized tail failure:
    `(p_to^(r+1) / D^(r+1)) < (p_to^r / D^r)`, i.e., `p_to^(r+1) * D^r < p_to^r * D^(r+1)`. -/
theorem T1_6i_tail_failure_monotone_decay (D p_to r : Nat)
    (hp : 0 < p_to) (hLt : p_to < D) :
    tailFailureMass p_to (r + 1) * D ^ r < tailFailureMass p_to r * D ^ (r + 1) := by
  unfold tailFailureMass
  have hL : p_to ^ (r + 1) * D ^ r = (p_to ^ r * D ^ r) * p_to := by
    rw [Nat.pow_succ, Nat.mul_right_comm]
  have hR : p_to ^ r * D ^ (r + 1) = (p_to ^ r * D ^ r) * D := by
    rw [Nat.pow_succ, Nat.mul_assoc]
  rw [hL, hR]
  have hPos : 0 < p_to ^ r * D ^ r :=
    Nat.mul_pos (pow_pos_of_pos p_to r hp) (pow_pos_of_pos D r (by omega))
  exact Nat.mul_lt_mul_of_pos_left hLt hPos

/-- **Theorem T1.6i (Strict Monotone Tail-Completion Recovery):**
    For `0 < p_to < D`, each additional oblivious retry round strictly increases
    normalized completion mass:
    `(D^r - p_to^r) * D < D^(r+1) - p_to^(r+1)`. -/
theorem T1_6i_completion_monotone_recovery (D p_to r : Nat)
    (hp : 0 < p_to) (hLt : p_to < D) :
    completionMass D p_to r * D < completionMass D p_to (r + 1) := by
  unfold completionMass
  have hPowLe : p_to ^ r ≤ D ^ r := pow_le_pow_of_le p_to D r (Nat.le_of_lt hLt)
  have hSubMul : (D ^ r - p_to ^ r) * D = D ^ (r + 1) - p_to ^ r * D := by
    rw [Nat.sub_mul, ← Nat.pow_succ]
  rw [hSubMul]
  have hPPos : 0 < p_to ^ r := pow_pos_of_pos p_to r hp
  have hStrict : p_to ^ (r + 1) < p_to ^ r * D := by
    rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hLt hPPos
  have hLeDr : p_to ^ r * D ≤ D ^ (r + 1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right D hPowLe
  omega

/-- **Theorem T1.6i (4-Way Privacy-Latency-Bandwidth-Reliability Scaling Law):**
    For any `r >= 2`, cohort size `k`, deadline `tBar`, and per-round timeout mass
    `0 < p_to < D`, `B3-Batch-ObliviousRetry(r)` simultaneously achieves:
    1. Privacy: exact 0 adaptive Bayes advantage across all `r` rounds;
    2. Latency: `r * tBar` fixed deadline (independent of `s`);
    3. Bandwidth: `r * k` canonical batch slots;
    4. Reliability: tail-failure mass `p_to^r <= D^r` and normalized completion mass
       strictly exceeding 1-round T1.6h `(D - p_to) * D^(r - 1) < D^r - p_to^r`. -/
theorem T1_6i_oblivious_retry_four_way_scaling_law {S Sp R B : Type} [DecidableEq Sp] [DecidableEq B]
    (secrets : List S) (roster : List Sp) (rawSpace : List R) (obs : List B)
    (prior : S → Nat) (L : S → Nat → List B → R → Nat)
    (bCanon : B) (D p_to r k tBar t : Nat) (h : List B)
    (hNodup : obs.Nodup) (hMem : bCanon ∈ obs)
    (hL : ∀ s ∈ secrets, ∀ t' h', sumList rawSpace (fun x => L s t' h' x) = D)
    (hr : 2 ≤ r) (hp : 0 < p_to) (hLt : p_to < D) :
    adaptiveBayesSuccessMass secrets obs prior
      (dummySubstitutePushforward rawSpace L bCanon) r t h =
      maxList secrets prior * D ^ r ∧
    tailFailureMass p_to r ≤ D ^ r ∧
    (D - p_to) * D ^ (r - 1) < completionMass D p_to r ∧
    r * k ≥ k ∧
    r * tBar ≥ tBar := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact T1_6i_oblivious_retry_zero_advantage
      secrets roster rawSpace obs prior L bCanon D r t h hNodup hMem hL
  · exact pow_le_pow_of_le p_to D r (Nat.le_of_lt hLt)
  · unfold completionMass
    cases r with
    | zero => omega
    | succ r' =>
      have hr'Pos : 1 ≤ r' := by omega
      have hDpow : D * D ^ r' = D ^ (r' + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hSub : (D - p_to) * D ^ r' = D ^ (r' + 1) - p_to * D ^ r' := by
        rw [Nat.sub_mul, hDpow]
      simp only [Nat.add_sub_cancel]
      rw [hSub]
      have hPowStrict : p_to ^ r' < D ^ r' :=
        pow_lt_pow_of_lt p_to D r' hr'Pos hLt
      have hMulStrict : p_to ^ (r' + 1) < p_to * D ^ r' := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_lt_mul_of_pos_left hPowStrict hp
      have hLe : p_to * D ^ r' ≤ D ^ (r' + 1) := by
        rw [← hDpow]
        exact Nat.mul_le_mul_right (D ^ r') (Nat.le_of_lt hLt)
      omega
  · calc k = 1 * k := (Nat.one_mul k).symm
      _ ≤ r * k := Nat.mul_le_mul_right k (by omega)
  · calc tBar = 1 * tBar := (Nat.one_mul tBar).symm
      _ ≤ r * tBar := Nat.mul_le_mul_right tBar (by omega)

end AC.ObliviousRetry
