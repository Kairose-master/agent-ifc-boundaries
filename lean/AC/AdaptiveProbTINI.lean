/-
  AC.AdaptiveProbTINI — Theorem T1.6e: Adaptive History-Dependent Multi-Turn
  Stochastic Composition.

  Strengthens T1.6d (AC.GeneralProbTINI, additive L1 composition for
  INDEPENDENT turns) to adaptive Markov kernels in which the kernel of turn t,
  K_t(s, h_{1:t-1}, o_t), may depend on the realized observation history
  h_{1:t-1} of all earlier turns (e.g. an adaptive AutoGen-style GroupChat
  manager that picks the next speaker from the conversation so far).

  Model (exact natural-number arithmetic, no Mathlib, no admitted goals,
  no postulated declarations):
  - Kernels are history-indexed families K : Nat → List O → O → Nat, where
    K t h o is the unnormalized mass of emitting observation o at turn t
    after realized history h. Histories are stored most-recent-first.
  - Every kernel row has common total mass D (row normalization), for every
    turn index and every history.
  - Traces are enumerated exhaustively by allTraces over a finite obsSpace.

  Key results:
  - T1_6e_adaptive_multiturn_additive_l1_bound:
      If for every turn offset t < n and EVERY history h the per-turn
      conditional L1 divergence between the two history-dependent kernels
      is ≤ eps t, then the cumulative n-turn adaptive trace L1 divergence is
      ≤ (∑_{t<n} eps t) · D^(n-1).
  - T1_6e_adaptive_multiturn_zero_divergence:
      If eps t = 0 for every turn and every history, the adaptive n-turn
      trace distributions are exactly equal (exact adaptive multi-turn
      StochasticRoomTINI).
  - T1_6e_adaptive_pairwise_zero_divergence:
      Pairwise form over arbitrary secret worlds s₁, s₂ of a secret-indexed
      adaptive kernel family.
  - T1_6e_independent_turns_recover_additive_bound:
      History-independent kernels are a special case, recovering the T1.6d
      additive shape.

  Evidence grade: L (machine-checked by Lean 4).
-/

import AC.GeneralProbTINI

namespace AC.AdaptiveProbTINI

open AC.GeneralProbTINI

/-! ### Trace Enumeration -/

/-- All observation traces of length n over a finite observation space
    (each trace stored in chronological order). -/
def allTraces {O : Type} (obsSpace : List O) : Nat → List (List O)
  | 0 => [[]]
  | n + 1 => obsSpace.flatMap (fun o => (allTraces obsSpace n).map (fun tr => o :: tr))

theorem sumList_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    sumList (xs.flatMap g) f = sumList xs (fun x => sumList (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, sumList_append, sumList_cons, ih]

theorem flatMap_singleton {α : Type} (xs : List α) :
    xs.flatMap (fun o => ([[o]] : List (List α))) = xs.map (fun o => [o]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl

theorem sumList_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumList (xs.map g) f = sumList xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumList_cons, ih]

/-! ### Adaptive History-Dependent Trace Mass -/

/-- An adaptive kernel family: K t h o = mass of observation o at turn t after
    realized history h (history stored most-recent-first). -/
abbrev AdaptiveKernel (O : Type) := Nat → List O → O → Nat

/-- Unnormalized probability mass of adaptive trace tr, starting at absolute
    turn index t₀ with realized (reversed) history h. -/
def adaptiveMass {O : Type} (K : AdaptiveKernel O) :
    Nat → List O → List O → Nat
  | _, _, [] => 1
  | t, h, o :: rest => K t h o * adaptiveMass K (t + 1) (o :: h) rest

@[simp] theorem adaptiveMass_nil {O : Type} (K : AdaptiveKernel O) (t : Nat) (h : List O) :
    adaptiveMass K t h [] = 1 := rfl

@[simp] theorem adaptiveMass_cons {O : Type} (K : AdaptiveKernel O) (t : Nat)
    (h : List O) (o : O) (rest : List O) :
    adaptiveMass K t h (o :: rest) = K t h o * adaptiveMass K (t + 1) (o :: h) rest := rfl

/-- Cumulative adaptive trace L1 divergence between kernel families K and Q
    over all n-turn traces, starting at turn t₀ with history h. -/
def adaptiveTraceL1 {O : Type} (obsSpace : List O) (K Q : AdaptiveKernel O)
    (n t : Nat) (h : List O) : Nat :=
  sumList (allTraces obsSpace n) (fun tr =>
    natDist (adaptiveMass K t h tr) (adaptiveMass Q t h tr))

/-- Adaptive additive budget: (∑_{i<n} eps (t₀ + i)) · D^(n-1) for n ≥ 1. -/
def adaptiveBudget (D : Nat) (eps : Nat → Nat) (n t : Nat) : Nat :=
  sumList (List.range n) (fun i => eps (t + i)) * D ^ (n - 1)

/-! ### Mass Conservation -/

/-- Total mass of all n-turn adaptive continuations is D^n when every kernel
    row (at every turn and every history) sums to D. -/
theorem adaptiveMass_total {O : Type} (obsSpace : List O) (K : AdaptiveKernel O) (D : Nat)
    (hK : ∀ t h, sumList obsSpace (fun o => K t h o) = D) :
    ∀ (n t : Nat) (h : List O),
      sumList (allTraces obsSpace n) (fun tr => adaptiveMass K t h tr) = D ^ n := by
  intro n
  induction n with
  | zero =>
    intro t h
    simp [allTraces]
  | succ n ih =>
    intro t h
    simp only [allTraces]
    rw [sumList_flatMap]
    have step : ∀ o ∈ obsSpace,
        sumList ((allTraces obsSpace n).map (fun tr => o :: tr))
          (fun tr => adaptiveMass K t h tr) =
        K t h o * D ^ n := by
      intro o _
      rw [sumList_map]
      have : (fun tr => adaptiveMass K t h (o :: tr)) =
          (fun tr => K t h o * adaptiveMass K (t + 1) (o :: h) tr) := by
        funext tr; rfl
      rw [this, sumList_mul_left, ih (t + 1) (o :: h)]
    rw [sumList_congr obsSpace step, sumList_mul_right, hK t h, Nat.pow_succ, Nat.mul_comm]

/-! ### Per-Step Decomposition Inequality -/

/-- One-step bound: the L1 distance of (n+1)-turn adaptive traces from history h
    is at most the per-turn conditional L1 at (t, h), scaled by the continuation
    mass D^n, plus D times the worst continuation divergence. -/
theorem adaptive_step_bound {O : Type} (obsSpace : List O) (K Q : AdaptiveKernel O) (D : Nat)
    (hK : ∀ t h, sumList obsSpace (fun o => K t h o) = D)
    (hQ : ∀ t h, sumList obsSpace (fun o => Q t h o) = D)
    (n t : Nat) (h : List O) (B : Nat)
    (hCont : ∀ o ∈ obsSpace, adaptiveTraceL1 obsSpace K Q n (t + 1) (o :: h) ≤ B) :
    adaptiveTraceL1 obsSpace K Q (n + 1) t h ≤
      l1Div obsSpace (K t h) (Q t h) * D ^ n + D * B := by
  unfold adaptiveTraceL1
  simp only [allTraces]
  rw [sumList_flatMap]
  -- Bound each observation branch
  have branch : ∀ o ∈ obsSpace,
      sumList ((allTraces obsSpace n).map (fun tr => o :: tr))
        (fun tr => natDist (adaptiveMass K t h tr) (adaptiveMass Q t h tr)) ≤
      natDist (K t h o) (Q t h o) * D ^ n +
        Q t h o * adaptiveTraceL1 obsSpace K Q n (t + 1) (o :: h) := by
    intro o _
    rw [sumList_map]
    have hpt : ∀ tr ∈ allTraces obsSpace n,
        natDist (adaptiveMass K t h (o :: tr)) (adaptiveMass Q t h (o :: tr)) ≤
          natDist (K t h o) (Q t h o) * adaptiveMass K (t + 1) (o :: h) tr +
            Q t h o * natDist (adaptiveMass K (t + 1) (o :: h) tr)
                              (adaptiveMass Q (t + 1) (o :: h) tr) := by
      intro tr _
      simp only [adaptiveMass_cons]
      exact natDist_mul_bound _ _ _ _
    have h1 := sumList_mono (allTraces obsSpace n) hpt
    rw [sumList_add, sumList_mul_left, sumList_mul_left,
        adaptiveMass_total obsSpace K D hK n (t + 1) (o :: h)] at h1
    exact h1
  have hsum := sumList_mono obsSpace branch
  rw [sumList_add] at hsum
  refine Nat.le_trans hsum (Nat.add_le_add ?_ ?_)
  · rw [sumList_mul_right]
    exact Nat.le_refl _
  · -- ∑_o Q t h o * contL1(o) ≤ ∑_o Q t h o * B = D * B
    have hq : ∀ o ∈ obsSpace,
        Q t h o * adaptiveTraceL1 obsSpace K Q n (t + 1) (o :: h) ≤ Q t h o * B :=
      fun o ho => Nat.mul_le_mul_left _ (hCont o ho)
    have := sumList_mono obsSpace hq
    rw [sumList_mul_right] at this
    have hQm : sumList obsSpace (fun o => Q t h o) = D := hQ t h
    rw [hQm] at this
    exact this

/-! ### Theorem T1.6e -/

/-- **Theorem T1.6e (Adaptive History-Dependent Multi-Turn Additive L1 Composition):**
    Let K and Q be adaptive kernel families whose rows all have common mass D.
    If at every turn offset i < n and EVERY realized history h, the per-turn
    conditional L1 divergence l1Div(K (t+i) h, Q (t+i) h) ≤ eps (t+i), then the
    cumulative n-turn adaptive trace L1 divergence is bounded by
    (∑_{i<n} eps (t+i)) · D^(n-1). -/
theorem T1_6e_adaptive_multiturn_additive_l1_bound {O : Type} (obsSpace : List O)
    (K Q : AdaptiveKernel O) (D : Nat) (eps : Nat → Nat)
    (hK : ∀ t h, sumList obsSpace (fun o => K t h o) = D)
    (hQ : ∀ t h, sumList obsSpace (fun o => Q t h o) = D) :
    ∀ (n t : Nat) (h : List O),
      (∀ i, i < n → ∀ h' : List O, l1Div obsSpace (K (t + i) h') (Q (t + i) h') ≤ eps (t + i)) →
      adaptiveTraceL1 obsSpace K Q n t h ≤ adaptiveBudget D eps n t := by
  intro n
  induction n with
  | zero =>
    intro t h _
    simp [adaptiveTraceL1, allTraces, adaptiveBudget, natDist_self]
  | succ n ih =>
    intro t h hEps
    cases n with
    | zero =>
      -- one turn: trace L1 equals the per-turn conditional L1 at (t, h)
      have hone : adaptiveTraceL1 obsSpace K Q 1 t h = l1Div obsSpace (K t h) (Q t h) := by
        unfold adaptiveTraceL1 l1Div
        simp only [allTraces]
        -- allTraces 1 = obsSpace.flatMap (fun o => [[o]])
        rw [sumList_flatMap]
        apply sumList_congr
        intro o _
        simp
      rw [hone]
      have := hEps 0 (Nat.succ_pos 0) h
      simp only [Nat.add_zero] at this
      simpa [adaptiveBudget] using this
    | succ m =>
      have hCont : ∀ o ∈ obsSpace,
          adaptiveTraceL1 obsSpace K Q (m + 1) (t + 1) (o :: h) ≤
            adaptiveBudget D eps (m + 1) (t + 1) := by
        intro o _
        apply ih (t + 1) (o :: h)
        intro i hi h'
        have := hEps (i + 1) (Nat.succ_lt_succ hi) h'
        have e : t + 1 + i = t + (i + 1) := by omega
        rw [e]
        exact this
      have hstep := adaptive_step_bound obsSpace K Q D hK hQ (m + 1) t h
        (adaptiveBudget D eps (m + 1) (t + 1)) hCont
      refine Nat.le_trans hstep ?_
      have hhead : l1Div obsSpace (K t h) (Q t h) ≤ eps t := by
        have := hEps 0 (Nat.succ_pos _) h
        simpa using this
      -- budget arithmetic
      have hbud : adaptiveBudget D eps (m + 1 + 1) t =
          eps t * D ^ (m + 1) + D * adaptiveBudget D eps (m + 1) (t + 1) := by
        unfold adaptiveBudget
        rw [List.range_succ_eq_map]
        simp only [sumList_cons, Nat.add_zero]
        rw [sumList_map]
        have hshift : sumList (List.range (m + 1)) (fun i => eps (t + (i + 1))) =
            sumList (List.range (m + 1)) (fun i => eps (t + 1 + i)) := by
          apply sumList_congr
          intro i _
          congr 1
          omega
        rw [hshift]
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.pow_succ]
        -- D * (S * D^m) = S * (D^m * D)
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [hbud]
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ hhead
      · exact Nat.mul_le_mul_left _ (Nat.le_refl _)

/-- The adaptive budget vanishes when every per-turn allowance is zero. -/
theorem adaptiveBudget_zero (D : Nat) (eps : Nat → Nat) (n t : Nat)
    (hZero : ∀ i, i < n → eps (t + i) = 0) :
    adaptiveBudget D eps n t = 0 := by
  unfold adaptiveBudget
  have : sumList (List.range n) (fun i => eps (t + i)) = 0 := by
    rw [sumList_eq_zero_iff]
    intro i hi
    exact hZero i (List.mem_range.mp hi)
  rw [this, Nat.zero_mul]

/-- **Theorem T1.6e corollary (Exact Adaptive Multi-Turn Stochastic TINI):**
    If at every turn and EVERY realized history the per-turn conditional L1
    divergence between the two adaptive kernels is zero, then the full n-turn
    adaptive trace distributions coincide exactly. -/
theorem T1_6e_adaptive_multiturn_zero_divergence {O : Type} (obsSpace : List O)
    (K Q : AdaptiveKernel O) (D : Nat)
    (hK : ∀ t h, sumList obsSpace (fun o => K t h o) = D)
    (hQ : ∀ t h, sumList obsSpace (fun o => Q t h o) = D)
    (n t : Nat) (h : List O)
    (hZero : ∀ i, i < n → ∀ h' : List O, l1Div obsSpace (K (t + i) h') (Q (t + i) h') = 0) :
    adaptiveTraceL1 obsSpace K Q n t h = 0 := by
  have hb := T1_6e_adaptive_multiturn_additive_l1_bound obsSpace K Q D (fun _ => 0) hK hQ n t h
    (fun i hi h' => Nat.le_of_eq (hZero i hi h'))
  rw [adaptiveBudget_zero D (fun _ => 0) n t (fun _ _ => rfl)] at hb
  exact Nat.le_zero.mp hb

/-- Secret-indexed adaptive kernel family: K s t h o. -/
abbrev SecretAdaptiveKernel (S O : Type) := S → Nat → List O → O → Nat

/-- **Theorem T1.6e (pairwise secret form):** for arbitrary secret worlds s₁, s₂,
    if at every turn and every realized history the conditional L1 divergence
    between worlds s₁ and s₂ is ≤ eps t, the cumulative adaptive trace L1
    divergence between s₁ and s₂ is ≤ (∑ eps t) · D^(n-1). -/
theorem T1_6e_adaptive_pairwise_additive_l1_bound {S O : Type} (obsSpace : List O)
    (K : SecretAdaptiveKernel S O) (D : Nat) (eps : Nat → Nat) (s₁ s₂ : S)
    (hK : ∀ s t h, sumList obsSpace (fun o => K s t h o) = D)
    (n t : Nat) (h : List O)
    (hEps : ∀ i, i < n → ∀ h' : List O,
      l1Div obsSpace (K s₁ (t + i) h') (K s₂ (t + i) h') ≤ eps (t + i)) :
    adaptiveTraceL1 obsSpace (K s₁) (K s₂) n t h ≤ adaptiveBudget D eps n t :=
  T1_6e_adaptive_multiturn_additive_l1_bound obsSpace (K s₁) (K s₂) D eps
    (hK s₁) (hK s₂) n t h hEps

/-- **Theorem T1.6e corollary (pairwise exact adaptive StochasticRoomTINI):**
    if every turn is conditionally oblivious between s₁ and s₂ at every history,
    the adaptive n-turn traces of s₁ and s₂ are indistinguishable (L1 = 0). -/
theorem T1_6e_adaptive_pairwise_zero_divergence {S O : Type} (obsSpace : List O)
    (K : SecretAdaptiveKernel S O) (D : Nat) (s₁ s₂ : S)
    (hK : ∀ s t h, sumList obsSpace (fun o => K s t h o) = D)
    (n t : Nat) (h : List O)
    (hZero : ∀ i, i < n → ∀ h' : List O,
      l1Div obsSpace (K s₁ (t + i) h') (K s₂ (t + i) h') = 0) :
    adaptiveTraceL1 obsSpace (K s₁) (K s₂) n t h = 0 :=
  T1_6e_adaptive_multiturn_zero_divergence obsSpace (K s₁) (K s₂) D
    (hK s₁) (hK s₂) n t h hZero

/-- History-independent (non-adaptive) kernel families are the special case of
    adaptive families with constant history dependence; T1.6e therefore
    strictly generalizes the independent-turn additive composition of T1.6d. -/
theorem T1_6e_history_independent_special_case {O : Type} (obsSpace : List O)
    (K Q : Nat → O → Nat) (D : Nat) (eps : Nat → Nat)
    (hK : ∀ t, sumList obsSpace (fun o => K t o) = D)
    (hQ : ∀ t, sumList obsSpace (fun o => Q t o) = D)
    (n : Nat)
    (hEps : ∀ i, i < n → l1Div obsSpace (K i) (Q i) ≤ eps i) :
    adaptiveTraceL1 obsSpace (fun t _ o => K t o) (fun t _ o => Q t o) n 0 [] ≤
      adaptiveBudget D eps n 0 :=
  T1_6e_adaptive_multiturn_additive_l1_bound obsSpace (fun t _ o => K t o) (fun t _ o => Q t o)
    D eps (fun t _ => hK t) (fun t _ => hQ t) n 0 []
    (fun i hi _ => by simpa using hEps i hi)

/-! ### Theorem T1.6f: Adaptive Multi-Turn Bayes-Optimal Attacker Advantage Bound -/

/-- Exact unnormalized Bayes-optimal attacker success mass over all n-turn
    adaptive observation traces starting at turn t with history h:
      ∑_{tr ∈ allTraces obsSpace n} max_{s ∈ secrets} (prior s * adaptiveMass (K s) t h tr).
    Dividing by (Z_prior * D^n) gives exact Bayes-optimal accuracy. -/
def adaptiveBayesSuccessMass {S O : Type} (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : SecretAdaptiveKernel S O) (n t : Nat) (h : List O) : Nat :=
  bayesSuccessMass secrets (allTraces obsSpace n) prior (fun s tr => adaptiveMass (K s) t h tr)

/-- **Theorem T1.6f (Adaptive Multi-Turn Bayes-Optimal Attacker Advantage Bound):**
    Lifts T1.6c to arbitrary history-dependent adaptive n-turn kernels: for any
    finite secret space, observation space, prior, secret-indexed adaptive
    kernel family K, and secret-independent adaptive baseline Q whose rows all
    sum to D, the Bayes-optimal attacker's scaled success mass over n-turn
    adaptive traces is bounded above by:
      maxPrior * D^n + ∑_{s ∈ secrets} prior s * adaptiveTraceL1(K s, Q, n, t, h). -/
theorem T1_6f_adaptive_bayes_advantage_bound {S O : Type}
    (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : SecretAdaptiveKernel S O) (Q : AdaptiveKernel O) (D : Nat)
    (hQ : ∀ t' h', sumList obsSpace (fun o => Q t' h' o) = D)
    (n t : Nat) (h : List O) :
    adaptiveBayesSuccessMass secrets obsSpace prior K n t h ≤
      maxList secrets prior * D ^ n +
        sumList secrets (fun s => prior s * adaptiveTraceL1 obsSpace (K s) Q n t h) := by
  unfold adaptiveBayesSuccessMass adaptiveTraceL1
  have hBase := T1_6_bayes_attacker_advantage_bound secrets (allTraces obsSpace n) prior
    (fun s tr => adaptiveMass (K s) t h tr) (fun tr => adaptiveMass Q t h tr)
  rw [adaptiveMass_total obsSpace Q D hQ n t h] at hBase
  exact hBase

/-- **Theorem T1.6f (Adaptive ε-Oblivious Multi-Turn Attacker Bound):**
    Combining T1.6c and T1.6e: if at every turn offset i < n and every
    realized history h', every secret's conditional kernel K s (t + i) h' is
    within L1 divergence ≤ eps (t + i) of the secret-independent adaptive
    baseline Q (t + i) h', then the Bayes-optimal attacker's n-turn success
    mass is bounded by:
      maxPrior * D^n + Z_prior * (∑_{i<n} eps (t + i)) * D^(n-1). -/
theorem T1_6f_adaptive_eps_oblivious_attacker_bound {S O : Type}
    (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : SecretAdaptiveKernel S O) (Q : AdaptiveKernel O)
    (D : Nat) (eps : Nat → Nat)
    (hK : ∀ s ∈ secrets, ∀ t' h', sumList obsSpace (fun o => K s t' h' o) = D)
    (hQ : ∀ t' h', sumList obsSpace (fun o => Q t' h' o) = D)
    (n t : Nat) (h : List O)
    (hEps : ∀ s ∈ secrets, ∀ i, i < n → ∀ h' : List O,
      l1Div obsSpace (K s (t + i) h') (Q (t + i) h') ≤ eps (t + i)) :
    adaptiveBayesSuccessMass secrets obsSpace prior K n t h ≤
      maxList secrets prior * D ^ n +
        sumList secrets prior * adaptiveBudget D eps n t := by
  have hBase := T1_6f_adaptive_bayes_advantage_bound secrets obsSpace prior K Q D hQ n t h
  have hDiv :
      sumList secrets (fun s => prior s * adaptiveTraceL1 obsSpace (K s) Q n t h) ≤
      sumList secrets prior * adaptiveBudget D eps n t := by
    rw [← sumList_mul_right]
    exact sumList_mono secrets (fun s hs =>
      Nat.mul_le_mul_left (prior s)
        (T1_6e_adaptive_multiturn_additive_l1_bound obsSpace (K s) Q D eps
          (hK s hs) hQ n t h (hEps s hs)))
  exact Nat.le_trans hBase (Nat.add_le_add_left hDiv _)

/-- **Theorem T1.6f corollary (Exact Adaptive Obliviousness Zero Advantage):**
    When every turn's conditional kernel is oblivious (L1 = 0 against Q at
    every turn and every history), the Bayes-optimal attacker's n-turn success
    mass collapses to EXACTLY maxPrior * D^n (zero inference gain over prior). -/
theorem T1_6f_adaptive_oblivious_zero_advantage {S O : Type}
    (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : SecretAdaptiveKernel S O) (Q : AdaptiveKernel O) (D : Nat)
    (hK : ∀ s ∈ secrets, ∀ t' h', sumList obsSpace (fun o => K s t' h' o) = D)
    (hQ : ∀ t' h', sumList obsSpace (fun o => Q t' h' o) = D)
    (n t : Nat) (h : List O)
    (hZero : ∀ s ∈ secrets, ∀ i, i < n → ∀ h' : List O,
      l1Div obsSpace (K s (t + i) h') (Q (t + i) h') = 0) :
    adaptiveBayesSuccessMass secrets obsSpace prior K n t h =
      maxList secrets prior * D ^ n := by
  unfold adaptiveBayesSuccessMass
  apply T1_6_oblivious_zero_advantage secrets (allTraces obsSpace n) prior
    (fun s tr => adaptiveMass (K s) t h tr) (fun tr => adaptiveMass Q t h tr) (D ^ n)
  · exact adaptiveMass_total obsSpace Q D hQ n t h
  · intro s hs tr htr
    have hL1 : adaptiveTraceL1 obsSpace (K s) Q n t h = 0 :=
      T1_6e_adaptive_multiturn_zero_divergence obsSpace (K s) Q D (hK s hs) hQ n t h (hZero s hs)
    have hEq := (l1Div_eq_zero_iff (allTraces obsSpace n)
      (fun tr' => adaptiveMass (K s) t h tr') (fun tr' => adaptiveMass Q t h tr')).mp hL1
    exact hEq tr htr

/-- **Theorem T1.6f corollary (Pairwise Adaptive Obliviousness Zero Advantage):**
    Without fixing an external baseline Q, if a reference secret s₀ ∈ secrets
    exists and every secret agrees with s₀ at every turn and history, then
    the Bayes-optimal attacker has zero advantage over prior guessing. -/
theorem T1_6f_adaptive_pairwise_oblivious_zero_advantage {S O : Type}
    (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : SecretAdaptiveKernel S O) (D : Nat) (s₀ : S)
    (hs₀ : s₀ ∈ secrets)
    (hK : ∀ s ∈ secrets, ∀ t' h', sumList obsSpace (fun o => K s t' h' o) = D)
    (n t : Nat) (h : List O)
    (hPair : ∀ s₁ ∈ secrets, ∀ s₂ ∈ secrets, ∀ i, i < n → ∀ h' : List O,
      l1Div obsSpace (K s₁ (t + i) h') (K s₂ (t + i) h') = 0) :
    adaptiveBayesSuccessMass secrets obsSpace prior K n t h =
      maxList secrets prior * D ^ n :=
  T1_6f_adaptive_oblivious_zero_advantage secrets obsSpace prior K (K s₀) D hK (hK s₀ hs₀) n t h
    (fun s hs i hi h' => hPair s hs s₀ hs₀ i hi h')

end AC.AdaptiveProbTINI
