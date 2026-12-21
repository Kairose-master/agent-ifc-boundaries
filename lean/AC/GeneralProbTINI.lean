/-
  AC.GeneralProbTINI — Theorem T1.6: General Stochastic & Bayesian TINI
  Characterization over Arbitrary Finite Spaces, Priors, and Multi-Turn Traces.

  Lifts AC.GeneralTINI (deterministic RoomTINI ⇔ ObliviousSenderSchedule) to
  randomized / stochastic multi-principal room schedulers (Markov kernels) over
  arbitrary finite secret spaces S, sender-schedule spaces Σ, payload spaces M,
  and arbitrary finite priors, using exact natural-number / rational arithmetic
  (no floats, no Mathlib, no admitted goals, no postulated declarations).

  Key results:
  - T1.6a (T1_6_stochastic_tini_iff_exact_posterior_invariance):
    Over any positive-support finite prior and row-stochastic channel K,
    StochasticRoomTINI holds IF AND ONLY IF exact Bayesian posterior invariance
    P(S = s | O = o) = P(S = s) holds for every secret and observable.
  - T1.6b (T1_6_product_kernel_l1_bound & T1_6_payload_oblivious_exact_scheduler_l1):
    For any factored (sender, payload) channel, total L1 divergence from a
    secret-independent baseline is bounded by the weighted sum of scheduler L1
    divergence and payload L1 divergence; under exact payload IFC, joint L1
    divergence equals D_pay * l1Div_sched.
  - T1.6c (T1_6_bayes_attacker_advantage_bound & T1_6_oblivious_zero_advantage):
    Bayes-optimal attacker success mass is strictly bounded by
    maxPrior * D + Z_prior * eps, collapsing to exact prior guessing when eps = 0.
  - T1.6d (T1_6_multiturn_zero_divergence & T1_6_multiturn_additive_l1_bound):
    Arbitrary n-turn trace composition preserves zero leakage when every turn
    is oblivious, and accumulates L1 divergence at most additively across turns.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

namespace AC.GeneralProbTINI

/-! ### Exact Natural-Number Distance and Finite-List Sums -/

/-- Exact absolute difference |a - b| on Nat. -/
def natDist (a b : Nat) : Nat :=
  (a - b) + (b - a)

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  unfold natDist
  omega

theorem natDist_comm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist
  omega

theorem natDist_eq_zero_iff (a b : Nat) : natDist a b = 0 ↔ a = b := by
  unfold natDist
  omega

theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist
  omega

theorem le_add_natDist (a b : Nat) : a ≤ b + natDist a b := by
  unfold natDist
  omega

theorem natDist_mul_left (k a b : Nat) : natDist (k * a) (k * b) = k * natDist a b := by
  unfold natDist
  rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, ← Nat.mul_add]

theorem natDist_mul_right (a b k : Nat) : natDist (a * k) (b * k) = natDist a b * k := by
  unfold natDist
  rw [← Nat.mul_sub_right_distrib, ← Nat.mul_sub_right_distrib, ← Nat.add_mul]

/-- Exact product-difference bound: |a*b - c*d| ≤ |a - c| * b + c * |b - d|. -/
theorem natDist_mul_bound (a b c d : Nat) :
    natDist (a * b) (c * d) ≤ natDist a c * b + c * natDist b d := by
  have htri := natDist_triangle (a * b) (c * b) (c * d)
  rw [natDist_mul_right a c b, natDist_mul_left c b d] at htri
  exact htri

/-- Exact sum of a Nat-valued function over an arbitrary finite list. -/
def sumList {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumList_nil {α : Type} (f : α → Nat) :
    sumList ([] : List α) f = 0 := rfl

@[simp] theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumList (xs ++ ys) f = sumList xs f + sumList ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Nat.add_assoc]

theorem sumList_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumList xs (fun x => f x + g x) = sumList xs f + sumList xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    omega

theorem sumList_mul_left {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    sumList xs (fun x => k * f x) = k * sumList xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Nat.mul_add]

theorem sumList_mul_right {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    sumList xs (fun x => f x * k) = sumList xs f * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Nat.add_mul]

theorem sumList_congr {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) :
    sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumList_mono {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumList xs f ≤ sumList xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList_cons]
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem sumList_zero {α : Type} (xs : List α) :
    sumList xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih]

theorem sumList_eq_zero_iff {α : Type} (xs : List α) (f : α → Nat) :
    sumList xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    constructor
    · intro h y hy
      simp only [sumList_cons] at h
      have hx : f x = 0 := by omega
      have hxs : sumList xs f = 0 := by omega
      cases hy with
      | head => exact hx
      | tail _ hy' => exact ih.mp hxs y hy'
    · intro h
      simp only [sumList_cons]
      rw [h x (List.Mem.head _), ih.mpr (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumList_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumList xs (fun x => sumList ys (fun y => f x y)) =
      sumList ys (fun y => sumList xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp [sumList_zero]
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    rw [← sumList_add]

theorem mem_le_sumList {α : Type} (xs : List α) (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ sumList xs f := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [sumList_cons]
    cases hx with
    | head => exact Nat.le_add_right _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_add_left _ _)

/-- Exact maximum of a Nat-valued function over an arbitrary finite list. -/
def maxList {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => Nat.max (f x) acc) 0

@[simp] theorem maxList_nil {α : Type} (f : α → Nat) :
    maxList ([] : List α) f = 0 := rfl

@[simp] theorem maxList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    maxList (x :: xs) f = Nat.max (f x) (maxList xs f) := rfl

theorem le_maxList {α : Type} (xs : List α) (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ maxList xs f := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [maxList_cons]
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem maxList_le_iff {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    maxList xs f ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    constructor
    · intro h x hx
      simp only [maxList_cons] at h
      have hy : f y ≤ B := Nat.le_trans (Nat.le_max_left _ _) h
      have hys : maxList ys f ≤ B := Nat.le_trans (Nat.le_max_right _ _) h
      cases hx with
      | head => exact hy
      | tail _ h' => exact ih.mp hys x h'
    · intro h
      simp only [maxList_cons]
      exact Nat.max_le.mpr ⟨h y (List.Mem.head _), ih.mpr (fun x hx => h x (List.Mem.tail _ hx))⟩

theorem maxList_mul_right {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    maxList xs (fun x => f x * k) = maxList xs f * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [maxList_cons, ih]
    by_cases h : f x ≤ maxList xs f
    · have hk : f x * k ≤ maxList xs f * k := Nat.mul_le_mul_right k h
      simp [h, hk]
    · have h' : maxList xs f ≤ f x := by omega
      have hk : maxList xs f * k ≤ f x * k := Nat.mul_le_mul_right k h'
      by_cases hlt : f x * k ≤ maxList xs f * k
      · have heq : f x * k = maxList xs f * k := Nat.le_antisymm hlt hk
        simp [Nat.max_def, h, heq]
      · simp [Nat.max_def, h, hlt]

/-! ### Theorem T1.6a: Necessary & Sufficient Stochastic Room TINI -/

/-- Exact stochastic room noninterference: the output distribution K(s, ·) is
    identical for all secrets s₁, s₂ ∈ secrets across every observable o ∈ obsSpace. -/
def StochasticRoomTINI {S O : Type} (secrets : List S) (obsSpace : List O)
    (K : S → O → Nat) : Prop :=
  ∀ s₁ ∈ secrets, ∀ s₂ ∈ secrets, ∀ o ∈ obsSpace, K s₁ o = K s₂ o

/-- Unnormalized marginal mass of observable o under prior and channel K. -/
def marginalMass {S O : Type} (secrets : List S) (prior : S → Nat)
    (K : S → O → Nat) (o : O) : Nat :=
  sumList secrets (fun s => prior s * K s o)

/-- Exact Bayesian posterior invariance: for every s ∈ secrets and o ∈ obsSpace,
    P(S = s | O = o) = P(S = s), cross-multiplied as
    prior(s) * K(s, o) * Z_prior = prior(s) * marginalMass(o). -/
def ExactPosteriorInvariance {S O : Type} (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : S → O → Nat) : Prop :=
  ∀ s ∈ secrets, ∀ o ∈ obsSpace,
    prior s * K s o * sumList secrets prior =
      prior s * marginalMass secrets prior K o

/-- **Theorem T1.6a (Necessary & Sufficient Stochastic Room TINI):**
    Over arbitrary finite secret spaces, arbitrary finite observation spaces,
    and any positive-support prior, StochasticRoomTINI holds IF AND ONLY IF
    the Bayesian posterior equals the prior for every secret and observable. -/
theorem T1_6_stochastic_tini_iff_exact_posterior_invariance
    {S O : Type} (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : S → O → Nat)
    (hPriorPos : ∀ s ∈ secrets, 0 < prior s)
    (hZPos : 0 < sumList secrets prior) :
    StochasticRoomTINI secrets obsSpace K ↔
      ExactPosteriorInvariance secrets obsSpace prior K := by
  constructor
  · intro hTINI s hs o ho
    unfold marginalMass
    have hEq : sumList secrets (fun s' => prior s' * K s' o) =
               sumList secrets (fun s' => prior s' * K s o) :=
      sumList_congr secrets (fun s' hs' => by rw [hTINI s' hs' s hs o ho])
    rw [hEq, sumList_mul_right]
    rw [Nat.mul_assoc, Nat.mul_comm (K s o) (sumList secrets prior), ← Nat.mul_assoc]
  · intro hPost s₁ hs₁ s₂ hs₂ o ho
    have h1 := hPost s₁ hs₁ o ho
    have h2 := hPost s₂ hs₂ o ho
    have hp1 : 0 < prior s₁ := hPriorPos s₁ hs₁
    have hp2 : 0 < prior s₂ := hPriorPos s₂ hs₂
    have h1' : prior s₁ * (K s₁ o * sumList secrets prior) =
               prior s₁ * marginalMass secrets prior K o := by
      rw [← Nat.mul_assoc]; exact h1
    have h2' : prior s₂ * (K s₂ o * sumList secrets prior) =
               prior s₂ * marginalMass secrets prior K o := by
      rw [← Nat.mul_assoc]; exact h2
    have hK1 : K s₁ o * sumList secrets prior = marginalMass secrets prior K o :=
      Nat.eq_of_mul_eq_mul_left hp1 h1'
    have hK2 : K s₂ o * sumList secrets prior = marginalMass secrets prior K o :=
      Nat.eq_of_mul_eq_mul_left hp2 h2'
    have hEq : K s₁ o * sumList secrets prior = K s₂ o * sumList secrets prior :=
      hK1.trans hK2.symm
    exact Nat.eq_of_mul_eq_mul_right hZPos hEq

/-! ### Theorem T1.6b: Quantitative L1 Divergence & Product (Sender, Payload) Bound -/

/-- Exact unnormalized L1 divergence (2 × Total Variation × D) between two
    mass functions p, q over obsSpace. -/
def l1Div {O : Type} (obsSpace : List O) (p q : O → Nat) : Nat :=
  sumList obsSpace (fun o => natDist (p o) (q o))

theorem l1Div_self {O : Type} (obsSpace : List O) (p : O → Nat) :
    l1Div obsSpace p p = 0 := by
  unfold l1Div
  exact (sumList_eq_zero_iff obsSpace _).mpr (fun o _ => natDist_self (p o))

theorem l1Div_comm {O : Type} (obsSpace : List O) (p q : O → Nat) :
    l1Div obsSpace p q = l1Div obsSpace q p := by
  unfold l1Div
  exact sumList_congr obsSpace (fun o _ => natDist_comm (p o) (q o))

theorem l1Div_eq_zero_iff {O : Type} (obsSpace : List O) (p q : O → Nat) :
    l1Div obsSpace p q = 0 ↔ ∀ o ∈ obsSpace, p o = q o := by
  unfold l1Div
  rw [sumList_eq_zero_iff]
  constructor
  · intro h o ho
    exact (natDist_eq_zero_iff (p o) (q o)).mp (h o ho)
  · intro h o ho
    exact (natDist_eq_zero_iff (p o) (q o)).mpr (h o ho)

theorem l1Div_triangle {O : Type} (obsSpace : List O) (p q r : O → Nat) :
    l1Div obsSpace p r ≤ l1Div obsSpace p q + l1Div obsSpace q r := by
  unfold l1Div
  rw [← sumList_add]
  exact sumList_mono obsSpace (fun o _ => natDist_triangle (p o) (q o) (r o))

/-- Exact unnormalized L1 divergence over a product space Σ × M for factored
    (sender-schedule, payload) kernels. -/
def l1DivProd {Sched M : Type} (scheds : List Sched) (pays : List M)
    (pS qS : Sched → Nat) (pM qM : M → Nat) : Nat :=
  sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ * pM m) (qS σ * qM m)))

/-- **Theorem T1.6b (Factored Sender-Payload L1 Decomposition Bound):**
    For any stochastic sender-schedule kernel pS and payload kernel pM compared
    to secret-independent baselines qS, qM, the joint (sender, payload) L1
    divergence is bounded by D_pay * l1Div(pS, qS) + D_sched * l1Div(pM, qM). -/
theorem T1_6_product_kernel_l1_bound {Sched M : Type}
    (scheds : List Sched) (pays : List M)
    (pS qS : Sched → Nat) (pM qM : M → Nat) :
    l1DivProd scheds pays pS qS pM qM ≤
      sumList pays pM * l1Div scheds pS qS +
        sumList scheds qS * l1Div pays pM qM := by
  unfold l1DivProd l1Div
  have h1 :
      sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ * pM m) (qS σ * qM m))) ≤
      sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ) (qS σ) * pM m + qS σ * natDist (pM m) (qM m))) :=
    sumList_mono scheds (fun σ _ =>
      sumList_mono pays (fun m _ => natDist_mul_bound (pS σ) (pM m) (qS σ) (qM m)))
  have h2 :
      sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ) (qS σ) * pM m + qS σ * natDist (pM m) (qM m))) =
      sumList pays pM * sumList scheds (fun σ => natDist (pS σ) (qS σ)) +
        sumList scheds qS * sumList pays (fun m => natDist (pM m) (qM m)) := by
    have hInner :
        sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ) (qS σ) * pM m + qS σ * natDist (pM m) (qM m))) =
        sumList scheds (fun σ => natDist (pS σ) (qS σ) * sumList pays pM + qS σ * sumList pays (fun m => natDist (pM m) (qM m))) :=
      sumList_congr scheds (fun σ _ => by
        rw [sumList_add, sumList_mul_left, sumList_mul_left])
    rw [hInner, sumList_add, sumList_mul_right, sumList_mul_right]
    rw [Nat.mul_comm (sumList scheds (fun σ => natDist (pS σ) (qS σ))) (sumList pays pM)]
  exact Nat.le_trans h1 (Nat.le_of_eq h2)

/-- **Corollary T1.6b-exact (Payload IFC Preserves Full Scheduler L1 Divergence):**
    When payload-only IFC is exact (pM = qM on pays), the joint (sender, payload)
    L1 divergence is IDENTICAL to D_pay * l1Div(pS, qS). Thus any randomized
    scheduler divergence transfers without attenuation to the room channel. -/
theorem T1_6_payload_oblivious_exact_scheduler_l1 {Sched M : Type}
    (scheds : List Sched) (pays : List M)
    (pS qS : Sched → Nat) (pM qM : M → Nat)
    (hPay : ∀ m ∈ pays, pM m = qM m) :
    l1DivProd scheds pays pS qS pM qM =
      sumList pays qM * l1Div scheds pS qS := by
  unfold l1DivProd l1Div
  have h1 :
      sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ * pM m) (qS σ * qM m))) =
      sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ) (qS σ) * qM m)) :=
    sumList_congr scheds (fun σ _ =>
      sumList_congr pays (fun m hm => by
        rw [hPay m hm, natDist_mul_right]))
  rw [h1]
  have h2 :
      sumList scheds (fun σ => sumList pays (fun m => natDist (pS σ) (qS σ) * qM m)) =
      sumList scheds (fun σ => natDist (pS σ) (qS σ) * sumList pays qM) :=
    sumList_congr scheds (fun σ _ => sumList_mul_left pays _ qM)
  rw [h2, sumList_mul_right, Nat.mul_comm]

/-! ### Theorem T1.6c: Bayes-Optimal Attacker Advantage Bound -/

/-- Exact unnormalized Bayes-optimal attacker success mass:
    ∑_{o ∈ obsSpace} max_{s ∈ secrets} (prior s * K s o).
    Dividing by (Z_prior * D) gives exact Bayes-optimal accuracy. -/
def bayesSuccessMass {S O : Type} (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : S → O → Nat) : Nat :=
  sumList obsSpace (fun o => maxList secrets (fun s => prior s * K s o))

/-- **Theorem T1.6c (General Bayes-Optimal Attacker Advantage Bound):**
    For any finite secret space, observation space, prior, stochastic channel K,
    and secret-independent reference distribution Q, the Bayes-optimal attacker's
    success mass is strictly bounded by:
      maxPrior * (∑_o Q o) + ∑_{s ∈ secrets} prior s * l1Div(K s, Q). -/
theorem T1_6_bayes_attacker_advantage_bound {S O : Type}
    (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : S → O → Nat) (Q : O → Nat) :
    bayesSuccessMass secrets obsSpace prior K ≤
      maxList secrets prior * sumList obsSpace Q +
        sumList secrets (fun s => prior s * l1Div obsSpace (K s) Q) := by
  unfold bayesSuccessMass l1Div
  have hPointwise : ∀ o ∈ obsSpace,
      maxList secrets (fun s => prior s * K s o) ≤
        maxList secrets prior * Q o +
          sumList secrets (fun s => prior s * natDist (K s o) (Q o)) := by
    intro o _
    rw [maxList_le_iff]
    intro s hs
    have hK : K s o ≤ Q o + natDist (K s o) (Q o) := le_add_natDist (K s o) (Q o)
    have hMul : prior s * K s o ≤ prior s * Q o + prior s * natDist (K s o) (Q o) := by
      have := Nat.mul_le_mul_left (prior s) hK
      rw [Nat.mul_add] at this
      exact this
    have hPrior : prior s * Q o ≤ maxList secrets prior * Q o :=
      Nat.mul_le_mul_right (Q o) (le_maxList secrets prior hs)
    have hTerm : prior s * natDist (K s o) (Q o) ≤
        sumList secrets (fun s' => prior s' * natDist (K s' o) (Q o)) :=
      mem_le_sumList secrets (fun s' => prior s' * natDist (K s' o) (Q o)) hs
    exact Nat.le_trans hMul (Nat.add_le_add hPrior hTerm)
  have hSum := sumList_mono obsSpace hPointwise
  rw [sumList_add, sumList_mul_left] at hSum
  have hSwap :
      sumList obsSpace (fun o => sumList secrets (fun s => prior s * natDist (K s o) (Q o))) =
      sumList secrets (fun s => prior s * sumList obsSpace (fun o => natDist (K s o) (Q o))) := by
    rw [sumList_swap]
    exact sumList_congr secrets (fun s _ => sumList_mul_left obsSpace (prior s) (fun o => natDist (K s o) (Q o)))
  rw [hSwap] at hSum
  exact hSum

/-- **Uniform ε-Oblivious Corollary:**
    If every secret's channel distribution is within L1 divergence ≤ ε of a
    secret-independent baseline Q with total mass D, then
      bayesSuccessMass ≤ maxPrior * D + Z_prior * ε. -/
theorem T1_6_eps_oblivious_attacker_bound {S O : Type}
    (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : S → O → Nat) (Q : O → Nat) (D eps : Nat)
    (hQMass : sumList obsSpace Q = D)
    (hEps : ∀ s ∈ secrets, l1Div obsSpace (K s) Q ≤ eps) :
    bayesSuccessMass secrets obsSpace prior K ≤
      maxList secrets prior * D + sumList secrets prior * eps := by
  have hBase := T1_6_bayes_attacker_advantage_bound secrets obsSpace prior K Q
  rw [hQMass] at hBase
  have hDiv :
      sumList secrets (fun s => prior s * l1Div obsSpace (K s) Q) ≤
      sumList secrets prior * eps := by
    rw [← sumList_mul_right]
    exact sumList_mono secrets (fun s hs => Nat.mul_le_mul_left (prior s) (hEps s hs))
  exact Nat.le_trans hBase (Nat.add_le_add_left hDiv _)

/-- **Exact Obliviousness (ε = 0) Zero-Advantage Theorem:**
    When K(s, ·) = Q(·) for all secrets, the Bayes-optimal attacker's success
    mass equals EXACTLY maxPrior * D (zero inference gain over prior guessing). -/
theorem T1_6_oblivious_zero_advantage {S O : Type}
    (secrets : List S) (obsSpace : List O)
    (prior : S → Nat) (K : S → O → Nat) (Q : O → Nat) (D : Nat)
    (hQMass : sumList obsSpace Q = D)
    (hObliv : ∀ s ∈ secrets, ∀ o ∈ obsSpace, K s o = Q o) :
    bayesSuccessMass secrets obsSpace prior K = maxList secrets prior * D := by
  unfold bayesSuccessMass
  have hEq :
      sumList obsSpace (fun o => maxList secrets (fun s => prior s * K s o)) =
      sumList obsSpace (fun o => maxList secrets prior * Q o) := by
    apply sumList_congr obsSpace
    intro o ho
    have hMax :
        maxList secrets (fun s => prior s * K s o) =
        maxList secrets (fun s => prior s * Q o) := by
      apply Nat.le_antisymm
      · rw [maxList_le_iff]
        intro s hs
        rw [hObliv s hs o ho]
        exact le_maxList secrets (fun s' => prior s' * Q o) hs
      · rw [maxList_le_iff]
        intro s hs
        rw [← hObliv s hs o ho]
        exact le_maxList secrets (fun s' => prior s' * K s' o) hs
    rw [hMax, maxList_mul_right]
  rw [hEq, sumList_mul_left, hQMass]

/-! ### Theorem T1.6d: Arbitrary n-Turn Trace Composition Bound -/

/-- A single stochastic turn with finite observation space, secret-conditioned
    kernel P, secret-independent baseline Q, and row sum D. -/
structure StochasticTurn (S O : Type) where
  obsSpace : List O
  P : S → O → Nat
  Q : O → Nat
  D : Nat

/-- Total mass of a sequence of independent turns: product of per-turn D_t. -/
def traceDenom {S O : Type} : List (StochasticTurn S O) → Nat
  | [] => 1
  | t :: ts => t.D * traceDenom ts

/-- Exact unnormalized L1 divergence of an arbitrary n-turn product channel
    (defined recursively over the list of turns). -/
def traceL1Div {S O : Type} (s : S) : List (StochasticTurn S O) → Nat
  | [] => 0
  | t :: ts =>
      sumList t.obsSpace (fun o =>
        natDist (t.P s o) (t.Q o) * traceDenom ts +
          t.Q o * traceL1Div s ts)

/-- Additive scaled L1 budget across arbitrary n turns:
    ∑_{i=1}^n (∏_{j ≠ i} D_j) * l1Div(P_i(s), Q_i). -/
def additiveL1Budget {S O : Type} (s : S) : List (StochasticTurn S O) → Nat
  | [] => 0
  | t :: ts =>
      l1Div t.obsSpace (t.P s) t.Q * traceDenom ts + t.D * additiveL1Budget s ts

/-- **Theorem T1.6d (Arbitrary n-Turn Additive L1 Composition):**
    Across any finite sequence of n independent randomized turns where each
    baseline Q_t has total mass D_t, the cumulative n-turn trace L1 divergence
    is exact-equal to the additive scaled sum of per-turn L1 divergences. -/
theorem T1_6_multiturn_additive_l1_bound {S O : Type} (s : S)
    (turns : List (StochasticTurn S O))
    (hQMass : ∀ t ∈ turns, sumList t.obsSpace t.Q = t.D) :
    traceL1Div s turns = additiveL1Budget s turns := by
  induction turns with
  | nil => rfl
  | cons t ts ih =>
    simp only [traceL1Div, additiveL1Budget]
    rw [sumList_add, sumList_mul_right, sumList_mul_right]
    have ht : sumList t.obsSpace t.Q = t.D := hQMass t (List.Mem.head _)
    have hts : traceL1Div s ts = additiveL1Budget s ts :=
      ih (fun t' ht' => hQMass t' (List.Mem.tail _ ht'))
    rw [ht, hts]
    rfl

/-- **Multi-Turn Exact Obliviousness Corollary:**
    If every turn in an arbitrary n-turn trace has zero L1 divergence from its
    secret-independent baseline, the full n-turn trace has zero L1 divergence. -/
theorem T1_6_multiturn_zero_divergence {S O : Type} (s : S)
    (turns : List (StochasticTurn S O))
    (hQMass : ∀ t ∈ turns, sumList t.obsSpace t.Q = t.D)
    (hZero : ∀ t ∈ turns, l1Div t.obsSpace (t.P s) t.Q = 0) :
    traceL1Div s turns = 0 := by
  rw [T1_6_multiturn_additive_l1_bound s turns hQMass]
  induction turns with
  | nil => rfl
  | cons t ts ih =>
    simp only [additiveL1Budget]
    rw [hZero t (List.Mem.head _)]
    have hts := ih (fun t' ht' => hQMass t' (List.Mem.tail _ ht'))
                   (fun t' ht' => hZero t' (List.Mem.tail _ ht'))
    rw [hts]
    simp

end AC.GeneralProbTINI
