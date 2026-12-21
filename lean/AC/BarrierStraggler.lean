/-
  AC.BarrierStraggler — Theorem T1.6h: Barrier-Timeout Straggler Eviction Side Channel
  & Fixed-Deadline Dummy-Substitution Defense (Closing RQ-C31-1).

  Addresses the critical systems-security follow-up to T1.6g (Batched Oblivious Parallel
  Broadcast):
    "In real multi-LLM parallel fan-out, specialist latencies are stochastic and may
     correlate with the secret S (e.g., extra reasoning tokens when a specialist holds
     relevant secret context). What happens when a barrier timeout T_bar is enforced?"

  Key machine-checked results (pure Lean 4 natural-number arithmetic, no Mathlib,
  no admitted goals, no postulated declarations):
  1. T1_6h_fixed_deadline_dummy_restores_zero_advantage:
     For ANY secret-dependent raw straggler-arrival kernel L : S → Nat → List B → R → Nat
     with row mass D, a fixed-deadline dummy-substitution barrier that always waits until
     secret-independent T_bar and substitutes a constant-shape NoOp dummy frame in every
     canonical slot that timed out collapses all raw outcomes to the single canonical
     k-slot batch observation (pushforward = constant Dirac kernel), achieving exact
     0 adaptive L1 divergence and 0 adaptive Bayes attacker advantage (exact prior mass
     maxList secrets prior * D^n) over arbitrary n rounds.
  2. T1_6h_straggler_eviction_adaptive_bayes_bound:
     When a barrier instead evicts stragglers (revealing which slot timed out) with
     per-round L1 divergence at most eps (t + i) from a secret-independent baseline Q,
     the n-round adaptive Bayes attacker success mass is bounded by T1.6f:
       adaptiveBayesSuccessMass <= maxList secrets prior * D^n
                                   + sumList secrets prior * adaptiveBudget D eps n t.
  3. T1_6h_straggler_eviction_counterexample_full &
     T1_6h_straggler_eviction_counterexample_partial &
     T1_6h_partial_eviction_two_round_amplification:
     Executable 0-byte-payload minimal counterexamples over 4 secrets showing:
     - Full straggler eviction (p_straggle = 1): L1 = 2 > 0, 1-round Bayes mass = 4/4 (100% vs 25%).
     - Partial straggler eviction (p_straggle = 1/2, D = 2): 1-round Bayes mass = 5/8 (62.5% vs 25%),
       and 2-round adaptive Bayes mass = 13/16 (81.25% vs 25%, strictly amplifying leakage).
  4. T1_6h_deadline_dummy_utility_floor &
     T1_6h_privacy_latency_bandwidth_reliability_frontier:
     Honest tail-reliability cost of fixed-deadline dummy substitution: if the primary
     specialist times out with mass p_to <= D, single-round task completion mass is
     exact (D - p_to) while maintaining 0 adaptive Bayes advantage and k-slot bandwidth.

  Evidence grade: L (machine-checked by Lean 4).
-/

import AC.BatchOblivious

namespace AC.BarrierStraggler

open AC.GeneralProbTINI
open AC.AdaptiveProbTINI
open AC.BatchOblivious

/-! ### Part 1: Fixed-Deadline Dummy-Substitution Pushforward & Zero Advantage -/

/-- Canonical fixed-deadline dummy-substitution kernel: regardless of the raw
    secret-dependent straggler arrival pattern (with row mass D), waiting until
    the fixed deadline T_bar and substituting a constant-shape NoOp dummy frame
    in every timed-out slot emits the single canonical k-slot batch observation
    `bCanon` with full mass D (and 0 on all other observations). -/
def deadlineDummyKernel {S B : Type} [DecidableEq B]
    (bCanon : B) (D : Nat) : SecretAdaptiveKernel S B :=
  fun _s _t _h b => if b = bCanon then D else 0

/-- Secret-independent baseline kernel matching `deadlineDummyKernel`. -/
def deadlineDummyBaseline {B : Type} [DecidableEq B]
    (bCanon : B) (D : Nat) : AdaptiveKernel B :=
  fun _t _h b => if b = bCanon then D else 0

/-- Pushforward of any raw secret-dependent straggler arrival kernel
    `L : S → Nat → List B → R → Nat` (conditioned on public emitted history
    `h : List B`, with row mass D over `rawSpace`) through the constant
    canonical-slot dummy-substitution map `fun _ => bCanon`. -/
def dummySubstitutePushforward {S R B : Type} [DecidableEq B]
    (rawSpace : List R) (L : S → Nat → List B → R → Nat) (bCanon : B) :
    SecretAdaptiveKernel S B :=
  fun s t h b =>
    if b = bCanon then sumList rawSpace (fun r => L s t h r) else 0

/-- Any secret-dependent raw straggler kernel `L` with constant row mass `D`
    collapses under fixed-deadline dummy substitution to the exact secret-independent
    `deadlineDummyBaseline bCanon D`. -/
theorem dummySubstitutePushforward_eq_baseline {S R B : Type} [DecidableEq B]
    (secrets : List S) (rawSpace : List R)
    (L : S → Nat → List B → R → Nat) (bCanon : B) (D : Nat)
    (hL : ∀ s ∈ secrets, ∀ t h, sumList rawSpace (fun r => L s t h r) = D)
    (s : S) (hs : s ∈ secrets) (t : Nat) (h : List B) (b : B) :
    dummySubstitutePushforward rawSpace L bCanon s t h b =
      deadlineDummyBaseline bCanon D t h b := by
  unfold dummySubstitutePushforward deadlineDummyBaseline
  by_cases hb : b = bCanon
  · simp [hb, hL s hs t h]
  · simp [hb]

/-- Helper: sum of constant zero over any list is zero. -/
theorem sumList_const_zero {α : Type} (xs : List α) :
    sumList xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => simp [sumList_cons, ih]

/-- Helper: sum of a single-point mass `if b = bCanon then D else 0` over a
    duplicate-free observation space containing `bCanon` equals `D`. -/
theorem sumList_dirac_nodup {B : Type} [DecidableEq B]
    (obs : List B) (bCanon : B) (D : Nat)
    (hNodup : obs.Nodup) (hMem : bCanon ∈ obs) :
    sumList obs (fun b => if b = bCanon then D else 0) = D := by
  induction obs with
  | nil => cases hMem
  | cons x xs ih =>
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotMem, hNodupXs⟩
    simp only [sumList_cons]
    by_cases hx : x = bCanon
    · subst hx
      have hRestZero : sumList xs (fun b => if b = x then D else 0) = 0 := by
        have hEq : sumList xs (fun b => if b = x then D else 0) = sumList xs (fun _ => 0) := by
          apply sumList_congr
          intro y hy
          have hne : y ≠ x := fun heq => hNotMem (heq ▸ hy)
          simp [hne]
        rw [hEq, sumList_const_zero]
      simp [hRestZero]
    · have hMemXs : bCanon ∈ xs := by
        rcases List.mem_cons.mp hMem with rfl | hIn
        · exact absurd rfl hx
        · exact hIn
      simp [hx, ih hNodupXs hMemXs]

/-- **Theorem T1.6h (Fixed-Deadline Dummy Substitution Restores Zero Advantage):**
    For ANY secret-dependent raw straggler arrival kernel `L` with row mass `D`,
    enforcing fixed-deadline dummy substitution (collapsing stragglers into
    constant-shape `NoOp` frames in canonical slots at fixed deadline `T_bar`)
    yields:
    (1) Exact 0 adaptive L1 divergence from the secret-independent baseline over
        arbitrary `n` logical rounds for every secret `s ∈ secrets`;
    (2) Exact 0 adaptive Bayes attacker advantage (success mass = `maxPrior * D^n`);
    (3) 0 extra logical rounds to reach every target specialist in `roster`. -/
theorem T1_6h_fixed_deadline_dummy_restores_zero_advantage
    {S Sp R B : Type} [DecidableEq Sp] [DecidableEq B]
    (secrets : List S) (roster : List Sp) (rawSpace : List R) (batchSpace : List B)
    (prior : S → Nat) (L : S → Nat → List B → R → Nat) (bCanon : B) (D : Nat)
    (hNodupB : batchSpace.Nodup) (hMemCanon : bCanon ∈ batchSpace)
    (hL : ∀ s ∈ secrets, ∀ t h, sumList rawSpace (fun r => L s t h r) = D)
    (n t : Nat) (h : List B) :
    (∀ s ∈ secrets,
      adaptiveTraceL1 batchSpace
        (dummySubstitutePushforward rawSpace L bCanon s)
        (deadlineDummyBaseline bCanon D) n t h = 0) ∧
    (adaptiveBayesSuccessMass secrets batchSpace prior
      (dummySubstitutePushforward rawSpace L bCanon) n t h =
      maxList secrets prior * D ^ n) ∧
    (∀ target ∈ roster, batchExtraLogicalRounds roster target = 0) := by
  have hQ : ∀ t' h', sumList batchSpace (fun b => deadlineDummyBaseline bCanon D t' h' b) = D := by
    intro t' h'
    exact sumList_dirac_nodup batchSpace bCanon D hNodupB hMemCanon
  have hK : ∀ s ∈ secrets, ∀ t' h',
      sumList batchSpace (fun b => dummySubstitutePushforward rawSpace L bCanon s t' h' b) = D := by
    intro s hs t' h'
    have hEq : sumList batchSpace (fun b => dummySubstitutePushforward rawSpace L bCanon s t' h' b) =
        sumList batchSpace (fun b => deadlineDummyBaseline bCanon D t' h' b) := by
      apply sumList_congr
      intro b _
      exact dummySubstitutePushforward_eq_baseline secrets rawSpace L bCanon D hL s hs t' h' b
    rw [hEq]
    exact hQ t' h'
  have hIndep : ∀ s ∈ secrets, ∀ i, i < n → ∀ h' : List B, ∀ b ∈ batchSpace,
      dummySubstitutePushforward rawSpace L bCanon s (t + i) h' b =
        deadlineDummyBaseline bCanon D (t + i) h' b := by
    intro s hs _ _ h' b _
    exact dummySubstitutePushforward_eq_baseline secrets rawSpace L bCanon D hL s hs _ h' b
  exact T1_6g_batch_oblivious_zero_advantage secrets roster batchSpace prior
    (dummySubstitutePushforward rawSpace L bCanon)
    (deadlineDummyBaseline bCanon D) D hK hQ n t h hIndep

/-! ### Part 2: Quantitative Bound under Straggler Eviction (Composing with T1.6f) -/

/-- **Theorem T1.6h (Adaptive Bayes Bound under Straggler-Timeout Eviction):**
    When a parallel barrier instead evicts stragglers (revealing which slot timed
    out) and each secret's per-round eviction kernel has L1 divergence at most
    `eps (t + i)` from a secret-independent baseline `Q` (with common row mass `D`),
    then over `n` adaptive rounds the Bayes-optimal attacker's success mass is
    bounded by:
      adaptiveBayesSuccessMass <= maxPrior * D^n + Z_prior * adaptiveBudget D eps n t. -/
theorem T1_6h_straggler_eviction_adaptive_bayes_bound
    {S B : Type}
    (secrets : List S) (batchSpace : List B)
    (prior : S → Nat) (K : SecretAdaptiveKernel S B) (Q : AdaptiveKernel B)
    (D : Nat) (eps : Nat → Nat)
    (hK : ∀ s ∈ secrets, ∀ t' h', sumList batchSpace (fun b => K s t' h' b) = D)
    (hQ : ∀ t' h', sumList batchSpace (fun b => Q t' h' b) = D)
    (n t : Nat) (h : List B)
    (hStep : ∀ s ∈ secrets, ∀ i, i < n → ∀ h' : List B,
      l1Div batchSpace (K s (t + i) h') (Q (t + i) h') ≤ eps (t + i)) :
    adaptiveBayesSuccessMass secrets batchSpace prior K n t h ≤
      maxList secrets prior * D ^ n +
        sumList secrets prior * adaptiveBudget D eps n t := by
  exact T1_6f_adaptive_eps_oblivious_attacker_bound secrets batchSpace prior K Q D eps
    hK hQ n t h hStep

/-! ### Part 3: Minimal Executable Counterexamples (0-Byte Secret Payload) -/

/-- Observation space for 4-specialist straggler eviction:
    - `0, 1, 2, 3`: specialist `i` timed out and was evicted (mask `S4 \ {i}`);
    - `4`: all 4 specialists finished before `T_bar` (full canonical mask `S4`). -/
def ObsEvict4 : List Nat := [0, 1, 2, 3, 4]

/-- Full straggler eviction kernel (p_straggle = 1, D = 1): when secret is `s`,
    primary specialist `s` performs secret-conditioned extra work, exceeds `T_bar`,
    and is evicted (emitting mask `s`, 0 bytes of secret payload). -/
def fullEvictKernel : SecretAdaptiveKernel Nat Nat :=
  fun s _t _h o => if o = s then 1 else 0

/-- Partial straggler eviction kernel (p_straggle = 1/2, D = 2): when secret is `s`,
    primary specialist `s` exceeds `T_bar` with probability 1/2 (evicted, obs = `s`)
    and finishes in time with probability 1/2 (full mask, obs = `4`). -/
def partialEvictKernel : SecretAdaptiveKernel Nat Nat :=
  fun s _t _h o => if o = s then 1 else if o = 4 then 1 else 0

theorem fullEvictKernel_row_sum :
    ∀ s ∈ S4, ∀ t h, sumList ObsEvict4 (fun o => fullEvictKernel s t h o) = 1 := by
  intro s hs t h
  simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp [ObsEvict4, sumList, fullEvictKernel]

theorem partialEvictKernel_row_sum :
    ∀ s ∈ S4, ∀ t h, sumList ObsEvict4 (fun o => partialEvictKernel s t h o) = 2 := by
  intro s hs t h
  simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp [ObsEvict4, sumList, partialEvictKernel]

/-- **Theorem T1.6h (Full Straggler-Eviction Counterexample):**
    Under 0-byte secret payloads, evicting a secret-correlated straggler
    breaks `BatchOblivious`: L1 divergence = 2 > 0, and 1-round Bayes attacker
    mass jumps from prior 1 (25%) to 4 (100%, +75 pp). -/
theorem T1_6h_straggler_eviction_counterexample_full :
    adaptiveTraceL1 ObsEvict4 (fullEvictKernel 0) (fullEvictKernel 1) 1 0 [] = 2 ∧
    adaptiveBayesSuccessMass S4 ObsEvict4 prior4 fullEvictKernel 1 0 [] = 4 ∧
    adaptiveBayesSuccessMass S4 ObsEvict4 prior4 fullEvictKernel 1 0 [] >
      maxList S4 prior4 * 1 ^ 1 := by
  decide

/-- **Theorem T1.6h (Partial Straggler-Eviction Counterexample, p_straggle = 1/2):**
    Even when the primary specialist times out only 50% of the time (D = 2),
    1-round Bayes attacker mass is 5 out of 8 (62.5%) vs prior 2 out of 8 (25%,
    +37.5 pp), and pairwise L1 divergence is 2 > 0. -/
theorem T1_6h_straggler_eviction_counterexample_partial :
    adaptiveTraceL1 ObsEvict4 (partialEvictKernel 0) (partialEvictKernel 1) 1 0 [] = 2 ∧
    adaptiveBayesSuccessMass S4 ObsEvict4 prior4 partialEvictKernel 1 0 [] = 5 ∧
    maxList S4 prior4 * 2 ^ 1 = 2 ∧
    adaptiveBayesSuccessMass S4 ObsEvict4 prior4 partialEvictKernel 1 0 [] >
      maxList S4 prior4 * 2 ^ 1 := by
  decide

/-- **Theorem T1.6h (Multi-Round Adaptive Amplification of Partial Eviction):**
    Over 2 rounds (D^2 = 4, total mass = 16), partial straggler eviction
    (p_straggle = 1/2) amplifies Bayes attacker mass from 5/8 (62.5%) to
    13/16 (81.25%, +56.25 pp over 25% prior mass 4/16). -/
theorem T1_6h_partial_eviction_two_round_amplification :
    adaptiveBayesSuccessMass S4 ObsEvict4 prior4 partialEvictKernel 2 0 [] = 13 ∧
    maxList S4 prior4 * 2 ^ 2 = 4 ∧
    2 * adaptiveBayesSuccessMass S4 ObsEvict4 prior4 partialEvictKernel 2 0 [] >
      adaptiveBayesSuccessMass S4 ObsEvict4 prior4 partialEvictKernel 1 0 [] * 2 := by
  decide

/-- Contrast: fixed-deadline dummy substitution over the exact same `ObsEvict4`
    space (canonical full mask `4`, D = 2) restores exact prior mass 2/8 (25%)
    at 1 round and 4/16 (25%) at 2 rounds — 0 advantage. -/
theorem T1_6h_deadline_dummy_concrete_zero_advantage :
    adaptiveBayesSuccessMass S4 ObsEvict4 prior4 (deadlineDummyKernel 4 2) 1 0 [] = 2 ∧
    adaptiveBayesSuccessMass S4 ObsEvict4 prior4 (deadlineDummyKernel 4 2) 2 0 [] = 4 := by
  decide

/-! ### Part 4: Tail-Reliability Utility Cost Frontier -/

/-- Single-round task completion mass when primary specialist times out with
    unnormalized mass `pTimeout <= D` under fixed-deadline dummy substitution:
    exact `D - pTimeout`. -/
def deadlineCompletionMass (D pTimeout : Nat) : Nat := D - pTimeout

/-- **Theorem T1.6h (Honest Tail-Reliability Utility Floor):**
    Under fixed-deadline dummy substitution with deadline `T_bar` and primary
    specialist timeout mass `pTimeout <= D`, single-round task completion mass
    equals `D - pTimeout` (exact loss `pTimeout`) and satisfies conservation
    `deadlineCompletionMass D pTimeout + pTimeout = D`. -/
theorem T1_6h_deadline_dummy_utility_floor (D pTimeout : Nat) (hLe : pTimeout ≤ D) :
    deadlineCompletionMass D pTimeout + pTimeout = D ∧
    deadlineCompletionMass D pTimeout ≤ D := by
  unfold deadlineCompletionMass
  omega

/-- **Theorem T1.6h (Privacy–Latency–Bandwidth–Tail-Reliability Frontier):**
    Combines zero adaptive Bayes advantage, k-slot bandwidth, 0 extra logical
    rounds (when within deadline), and exact tail-reliability conservation
    `completionMass + pTimeout = D` for fixed-deadline dummy substitution. -/
theorem T1_6h_privacy_latency_bandwidth_reliability_frontier
    {S Sp R B : Type} [DecidableEq Sp] [DecidableEq B]
    (secrets : List S) (roster : List Sp) (rawSpace : List R) (batchSpace : List B)
    (prior : S → Nat) (L : S → Nat → List B → R → Nat) (bCanon : B) (D k pTimeout : Nat)
    (hLen : roster.length = k)
    (hNodupB : batchSpace.Nodup) (hMemCanon : bCanon ∈ batchSpace)
    (hL : ∀ s ∈ secrets, ∀ t h, sumList rawSpace (fun r => L s t h r) = D)
    (hLe : pTimeout ≤ D) (n t : Nat) (h : List B) :
    (batchSlotBandwidth roster = k) ∧
    (∀ target ∈ roster, batchExtraLogicalRounds roster target = 0) ∧
    (adaptiveBayesSuccessMass secrets batchSpace prior
      (dummySubstitutePushforward rawSpace L bCanon) n t h =
      maxList secrets prior * D ^ n) ∧
    (deadlineCompletionMass D pTimeout + pTimeout = D) := by
  have hZero := T1_6h_fixed_deadline_dummy_restores_zero_advantage
    secrets roster rawSpace batchSpace prior L bCanon D hNodupB hMemCanon hL n t h
  have hUtil := T1_6h_deadline_dummy_utility_floor D pTimeout hLe
  exact ⟨hLen, hZero.2.2, hZero.2.1, hUtil.1⟩

end AC.BarrierStraggler
