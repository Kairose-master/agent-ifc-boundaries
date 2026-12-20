/-
  AC.Stochastic — Theorems T6.1 and T6.2: Exact Finite-Distribution Markov-Kernel
  Data Processing Inequality (DPI) for Stochastic LLM Summarization and
  Probabilistic Channels.

  All probability weights and Markov transition kernels are represented over exact
  natural numbers (no floating point, no external libraries), comparing rational
  posterior bounds by cross-multiplication:
    P(secret = s | Y = y) ≤ p / q
      ⟺ pushforwardSecretMass(y, s) * q ≤ pushforwardTotalMass(y) * p.

  Proves:
  - Conservation of probability mass under row-stochastic Markov kernels;
  - T6.1 (Stochastic Post-Processing / Noisy-Summary Leakage Counterexample):
    A strictly randomized (full-support, temperature > 0) LLM summarizer whose
    output phrasing distribution has a 3/4 vs 1/4 bias on a secret bit strictly
    violates the 1/2 prior posterior bound, showing randomization alone does not
    guarantee noninterference;
  - T6.2 (Exact Stochastic Markov-Kernel DPI, Oblivious Channel Invariance, and
    Multi-Hop Kernel Composition Soundness):
    Post-processing an intermediate observation X that satisfies worst-case
    posterior bound p/q through ANY secret-independent Markov kernel K : X → Y
    preserves the exact bound p/q for every output y; oblivious kernels preserve
    the exact prior ratio; and composing two secret-independent Markov kernels
    K₂ ∘ K₁ preserves row-stochasticity and the worst-case posterior bound p/q.

  Evidence grade: L (machine-checked by Lean 4, zero admitted goals, zero postulated declarations).
-/
import AC.PosteriorBound

namespace AC.Stochastic

/-- A finite discrete Markov kernel with exact natural-number transition weights. -/
abbrev Kernel (X Y : Type) := X → Y → Nat

/-- A kernel is row-stochastic with constant positive row sum R over support list ys. -/
def RowStochastic {X Y : Type} (ys : List Y) (K : Kernel X Y) (R : Nat) : Prop :=
  R > 0 ∧ ∀ x : X, (ys.map (K x)).sum = R

/-- A kernel is oblivious if its output distribution is independent of its input x. -/
def ObliviousKernel {X Y : Type} (K : Kernel X Y) : Prop :=
  ∀ (x₁ x₂ : X) (y : Y), K x₁ y = K x₂ y

/-- Exact integer composition of two Markov kernels: (K₂ ∘ K₁)(x, z) = ∑_{y ∈ ys} K₁(x, y) * K₂(y, z). -/
def composedKernel {X Y Z : Type} (ys : List Y) (K₁ : Kernel X Y) (K₂ : Kernel Y Z) : Kernel X Z :=
  fun x z => (ys.map (fun y => K₁ x y * K₂ y z)).sum

/-- Total prior weight of a weighted world-observation table μ : List (W × X × Nat). -/
def totalMass {W X : Type} (μ : List (W × X × Nat)) : Nat :=
  (μ.map (fun e => e.2.2)).sum

/-- Prior weight of worlds with secret = s. -/
def priorSecretMass {W X : Type} (sec : W → Bool) (μ : List (W × X × Nat)) (s : Bool) : Nat :=
  ((μ.filter (fun e => sec e.1 == s)).map (fun e => e.2.2)).sum

/-- Intermediate observation weight for observation x. -/
def obsMass {W X : Type} [DecidableEq X] (μ : List (W × X × Nat)) (x : X) : Nat :=
  ((μ.filter (fun e => decide (e.2.1 = x))).map (fun e => e.2.2)).sum

/-- Intermediate observation weight for observation x and secret = s. -/
def obsSecretMass {W X : Type} [DecidableEq X] (sec : W → Bool)
    (μ : List (W × X × Nat)) (x : X) (s : Bool) : Nat :=
  ((μ.filter (fun e => decide (e.2.1 = x) && (sec e.1 == s))).map (fun e => e.2.2)).sum

/-- Pushforward total weight at output y under a secret-independent Markov kernel K : Kernel X Y. -/
def pushforwardTotalMass {W X Y : Type} (μ : List (W × X × Nat)) (K : Kernel X Y) (y : Y) : Nat :=
  (μ.map (fun e => e.2.2 * K e.2.1 y)).sum

/-- Pushforward secret weight at output y and secret = s under a secret-independent Markov kernel K. -/
def pushforwardSecretMass {W X Y : Type} (sec : W → Bool)
    (μ : List (W × X × Nat)) (K : Kernel X Y) (y : Y) (s : Bool) : Nat :=
  ((μ.filter (fun e => sec e.1 == s)).map (fun e => e.2.2 * K e.2.1 y)).sum

/-- Pushforward total weight under a world/secret-dependent randomized channel K : W → Y → Nat. -/
def biasedTotalMass {W X Y : Type} (μ : List (W × X × Nat)) (K : W → Y → Nat) (y : Y) : Nat :=
  (μ.map (fun e => e.2.2 * K e.1 y)).sum

/-- Pushforward secret weight under a world/secret-dependent randomized channel K : W → Y → Nat. -/
def biasedSecretMass {W X Y : Type} (sec : W → Bool)
    (μ : List (W × X × Nat)) (K : W → Y → Nat) (y : Y) (s : Bool) : Nat :=
  ((μ.filter (fun e => sec e.1 == s)).map (fun e => e.2.2 * K e.1 y)).sum

/-- Exact worst-case posterior bound p/q on the intermediate observation X. -/
def IntermediatePosteriorBound {W X : Type} [DecidableEq X] (sec : W → Bool)
    (μ : List (W × X × Nat)) (p q : Nat) : Prop :=
  ∀ (x : X) (s : Bool), obsSecretMass sec μ x s * q ≤ obsMass μ x * p

/-- Exact worst-case posterior bound p/q on the pushforward output Y. -/
def PushforwardPosteriorBound {W X Y : Type} (sec : W → Bool)
    (μ : List (W × X × Nat)) (K : Kernel X Y) (p q : Nat) : Prop :=
  ∀ (y : Y) (s : Bool), pushforwardSecretMass sec μ K y s * q ≤ pushforwardTotalMass μ K y * p

/-! ### Helper algebraic lemmas over List.sum -/

theorem sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : f a ≤ g a := h a (List.mem_cons_self ..)
    have has : (as.map f).sum ≤ (as.map g).sum :=
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

theorem sum_map_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction lb with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons, Nat.zero_add]
      exact ihb
  | cons a as iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    rw [← sum_map_add]

theorem sum_indicator_nodup {X : Type} [DecidableEq X] (xs : List X) (x₀ : X) (v : X → Nat)
    (hnodup : xs.Nodup) (hmem : x₀ ∈ xs) :
    (xs.map (fun x => if x₀ = x then v x else 0)).sum = v x₀ := by
  induction xs with
  | nil => cases hmem
  | cons a as ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_as⟩ := hnodup
    simp only [List.map_cons, List.sum_cons]
    by_cases heq : x₀ = a
    · subst heq
      have hzero : (as.map (fun x => if x₀ = x then v x else 0)).sum = 0 := by
        have haux : ∀ l : List X, x₀ ∉ l → (l.map (fun x => if x₀ = x then v x else 0)).sum = 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons b bs ihb =>
            simp only [List.mem_cons, not_or] at hl
            simp only [List.map_cons, List.sum_cons, hl.1, ↓reduceIte, Nat.zero_add]
            exact ihb hl.2
        exact haux as hnotmem
      simp [hzero]
    · simp only [heq, ↓reduceIte, Nat.zero_add]
      have hmem_as : x₀ ∈ as := by
        cases hmem with
        | head => exact absurd rfl heq
        | tail _ h => exact h
      exact ih hnodup_as hmem_as

/-! ### Row-stochasticity and probability mass conservation -/

/-- Composing two row-stochastic Markov kernels yields a row-stochastic kernel with row sum R₁ * R₂. -/
theorem composedKernel_rowStochastic {X Y Z : Type} (ys : List Y) (zs : List Z)
    (K₁ : Kernel X Y) (K₂ : Kernel Y Z) (R₁ R₂ : Nat)
    (h₁ : RowStochastic ys K₁ R₁) (h₂ : RowStochastic zs K₂ R₂) :
    RowStochastic zs (composedKernel ys K₁ K₂) (R₁ * R₂) := by
  refine ⟨Nat.mul_pos h₁.1 h₂.1, ?_⟩
  intro x
  unfold composedKernel
  rw [sum_map_swap]
  have hinner : ∀ y : Y, (zs.map (fun z => K₁ x y * K₂ y z)).sum = K₁ x y * R₂ := by
    intro y
    rw [sum_map_mul_left, h₂.2 y]
  have hmap : ys.map (fun y => (zs.map (fun z => K₁ x y * K₂ y z)).sum) =
              ys.map (fun y => K₁ x y * R₂) := by
    congr 1; funext y; exact hinner y
  rw [hmap, sum_map_mul_right, h₁.2 x]

/-- Conservation of total probability mass under a row-stochastic Markov kernel. -/
theorem pushforward_totalMass_conserved {W X Y : Type} (ys : List Y)
    (μ : List (W × X × Nat)) (K : Kernel X Y) (R : Nat)
    (hK : RowStochastic ys K R) :
    (ys.map (pushforwardTotalMass μ K)).sum = totalMass μ * R := by
  unfold pushforwardTotalMass totalMass
  rw [← sum_map_swap]
  have hinner : ∀ e : W × X × Nat, (ys.map (fun y => e.2.2 * K e.2.1 y)).sum = e.2.2 * R := by
    intro e
    rw [sum_map_mul_left, hK.2 e.2.1]
  have hmap : μ.map (fun e => (ys.map (fun y => e.2.2 * K e.2.1 y)).sum) =
              μ.map (fun e => e.2.2 * R) := by
    congr 1; funext e; exact hinner e
  rw [hmap, sum_map_mul_right]

/-- Conservation of secret probability mass under a row-stochastic Markov kernel. -/
theorem pushforward_secretMass_conserved {W X Y : Type} (ys : List Y)
    (sec : W → Bool) (μ : List (W × X × Nat)) (K : Kernel X Y) (R : Nat) (s : Bool)
    (hK : RowStochastic ys K R) :
    (ys.map (fun y => pushforwardSecretMass sec μ K y s)).sum = priorSecretMass sec μ s * R := by
  unfold pushforwardSecretMass priorSecretMass
  rw [← sum_map_swap]
  have hinner : ∀ e : W × X × Nat, (ys.map (fun y => e.2.2 * K e.2.1 y)).sum = e.2.2 * R := by
    intro e
    rw [sum_map_mul_left, hK.2 e.2.1]
  have hmap : (μ.filter (fun e => sec e.1 == s)).map (fun e => (ys.map (fun y => e.2.2 * K e.2.1 y)).sum) =
              (μ.filter (fun e => sec e.1 == s)).map (fun e => e.2.2 * R) := by
    congr 1; funext e; exact hinner e
  rw [hmap, sum_map_mul_right]

/-! ### Partitioning pushforward mass by intermediate observation x -/

theorem pushforwardTotalMass_eq_sum_obsMass {W X Y : Type} [DecidableEq X]
    (xs : List X) (μ : List (W × X × Nat)) (K : Kernel X Y) (y : Y)
    (hnodup : xs.Nodup) (hcover : ∀ e ∈ μ, e.2.1 ∈ xs) :
    pushforwardTotalMass μ K y = (xs.map (fun x => obsMass μ x * K x y)).sum := by
  induction μ with
  | nil =>
    simp only [pushforwardTotalMass, obsMass, List.filter_nil, List.map_nil, List.sum_nil,
               Nat.zero_mul]
    have hzero : ∀ l : List X, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => simp | cons _ _ ihl => simp [ihl]
    exact (hzero xs).symm
  | cons e es ih =>
    have hmem_e : e.2.1 ∈ xs := hcover e (List.mem_cons_self ..)
    have hcover_es : ∀ e' ∈ es, e'.2.1 ∈ xs :=
      fun e' h' => hcover e' (List.mem_cons_of_mem e h')
    simp only [pushforwardTotalMass, List.map_cons, List.sum_cons]
    rw [show (es.map (fun e' => e'.2.2 * K e'.2.1 y)).sum = pushforwardTotalMass es K y from rfl]
    rw [ih hcover_es]
    have hstep : ∀ x : X, obsMass (e :: es) x * K x y =
        (if e.2.1 = x then e.2.2 * K x y else 0) + obsMass es x * K x y := by
      intro x
      unfold obsMass
      by_cases h : e.2.1 = x
      · simp [h, Nat.add_mul]
      · simp [h]
    have hmap : xs.map (fun x => obsMass (e :: es) x * K x y) =
                xs.map (fun x => (if e.2.1 = x then e.2.2 * K x y else 0) + obsMass es x * K x y) := by
      congr 1; funext x; exact hstep x
    rw [hmap, sum_map_add]
    have hind := sum_indicator_nodup xs e.2.1 (fun x => e.2.2 * K x y) hnodup hmem_e
    rw [hind]

theorem pushforwardSecretMass_eq_sum_obsSecretMass {W X Y : Type} [DecidableEq X]
    (xs : List X) (sec : W → Bool) (μ : List (W × X × Nat)) (K : Kernel X Y) (y : Y) (s : Bool)
    (hnodup : xs.Nodup) (hcover : ∀ e ∈ μ, e.2.1 ∈ xs) :
    pushforwardSecretMass sec μ K y s = (xs.map (fun x => obsSecretMass sec μ x s * K x y)).sum := by
  induction μ with
  | nil =>
    simp only [pushforwardSecretMass, obsSecretMass, List.filter_nil, List.map_nil, List.sum_nil,
               Nat.zero_mul]
    have hzero : ∀ l : List X, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => simp | cons _ _ ihl => simp [ihl]
    exact (hzero xs).symm
  | cons e es ih =>
    have hmem_e : e.2.1 ∈ xs := hcover e (List.mem_cons_self ..)
    have hcover_es : ∀ e' ∈ es, e'.2.1 ∈ xs :=
      fun e' h' => hcover e' (List.mem_cons_of_mem e h')
    cases hsec : (sec e.1 == s) with
    | false =>
      have hlhs : pushforwardSecretMass sec (e :: es) K y s = pushforwardSecretMass sec es K y s := by
        simp [pushforwardSecretMass, hsec]
      have hrhs : ∀ x : X, obsSecretMass sec (e :: es) x s = obsSecretMass sec es x s := by
        intro x
        simp [obsSecretMass, hsec]
      rw [hlhs, ih hcover_es]
      congr 1
      congr 1
      funext x
      rw [hrhs x]
    | true =>
      have hlhs : pushforwardSecretMass sec (e :: es) K y s =
          e.2.2 * K e.2.1 y + pushforwardSecretMass sec es K y s := by
        simp [pushforwardSecretMass, hsec]
      rw [hlhs, ih hcover_es]
      have hstep : ∀ x : X, obsSecretMass sec (e :: es) x s * K x y =
          (if e.2.1 = x then e.2.2 * K x y else 0) + obsSecretMass sec es x s * K x y := by
        intro x
        unfold obsSecretMass
        by_cases h : e.2.1 = x
        · simp [h, hsec, Nat.add_mul]
        · simp [h, hsec]
      have hmap : xs.map (fun x => obsSecretMass sec (e :: es) x s * K x y) =
                  xs.map (fun x => (if e.2.1 = x then e.2.2 * K x y else 0) + obsSecretMass sec es x s * K x y) := by
        congr 1; funext x; exact hstep x
      rw [hmap, sum_map_add]
      have hind := sum_indicator_nodup xs e.2.1 (fun x => e.2.2 * K x y) hnodup hmem_e
      rw [hind]

/-! ### Theorem T6.2: Exact Stochastic Markov-Kernel Data Processing Inequality -/

/-- **Theorem T6.2 (Stochastic Markov-Kernel DPI):**
    If every intermediate observation x already satisfies worst-case posterior bound p/q,
    then post-processing x through ANY secret-independent Markov kernel K : Kernel X Y
    preserves the exact worst-case posterior bound p/q for every output y. -/
theorem T6_2_markov_DPI {W X Y : Type} [DecidableEq X]
    (xs : List X) (sec : W → Bool) (μ : List (W × X × Nat)) (K : Kernel X Y) (p q : Nat)
    (hnodup : xs.Nodup) (hcover : ∀ e ∈ μ, e.2.1 ∈ xs)
    (hbound : IntermediatePosteriorBound sec μ p q) :
    PushforwardPosteriorBound sec μ K p q := by
  intro y s
  rw [pushforwardSecretMass_eq_sum_obsSecretMass xs sec μ K y s hnodup hcover]
  rw [pushforwardTotalMass_eq_sum_obsMass xs μ K y hnodup hcover]
  rw [← sum_map_mul_right, ← sum_map_mul_right]
  apply sum_map_le
  intro x _
  have hx := hbound x s
  calc
    obsSecretMass sec μ x s * K x y * q
        = (obsSecretMass sec μ x s * q) * K x y := by
            rw [Nat.mul_right_comm]
    _ ≤ (obsMass μ x * p) * K x y := Nat.mul_le_mul_right (K x y) hx
    _ = obsMass μ x * K x y * p := by
            rw [Nat.mul_right_comm]

/-- **Theorem T6.2 (Sequential Pushforward = Composed Kernel Pushforward):**
    Applying K₁ then K₂ produces the exact same pushforward mass as applying composedKernel ys K₁ K₂. -/
theorem pushforwardTotalMass_composed {W X Y Z : Type} (ys : List Y)
    (μ : List (W × X × Nat)) (K₁ : Kernel X Y) (K₂ : Kernel Y Z) (z : Z) :
    pushforwardTotalMass μ (composedKernel ys K₁ K₂) z =
    (ys.map (fun y => pushforwardTotalMass μ K₁ y * K₂ y z)).sum := by
  unfold pushforwardTotalMass composedKernel
  have h1 : ∀ e : W × X × Nat,
      e.2.2 * (ys.map (fun y => K₁ e.2.1 y * K₂ y z)).sum =
      (ys.map (fun y => e.2.2 * (K₁ e.2.1 y * K₂ y z))).sum := by
    intro e
    rw [sum_map_mul_left]
  have hmap1 : μ.map (fun e => e.2.2 * (ys.map (fun y => K₁ e.2.1 y * K₂ y z)).sum) =
               μ.map (fun e => (ys.map (fun y => e.2.2 * (K₁ e.2.1 y * K₂ y z))).sum) := by
    congr 1; funext e; exact h1 e
  rw [hmap1, sum_map_swap]
  congr 1
  congr 1
  funext y
  rw [← sum_map_mul_right]
  congr 1
  congr 1
  funext e
  rw [Nat.mul_assoc]

/-- **Theorem T6.2 (Multi-Hop Stochastic Kernel Composition DPI):**
    Composing two secret-independent Markov kernels K₂ ∘ K₁ preserves the worst-case
    posterior bound p/q across multi-hop stochastic LLM summarization pipelines. -/
theorem T6_2_composed_kernel_DPI {W X Y Z : Type} [DecidableEq X]
    (xs : List X) (ys : List Y) (sec : W → Bool) (μ : List (W × X × Nat))
    (K₁ : Kernel X Y) (K₂ : Kernel Y Z) (p q : Nat)
    (hnodup : xs.Nodup) (hcover : ∀ e ∈ μ, e.2.1 ∈ xs)
    (hbound : IntermediatePosteriorBound sec μ p q) :
    PushforwardPosteriorBound sec μ (composedKernel ys K₁ K₂) p q :=
  T6_2_markov_DPI xs sec μ (composedKernel ys K₁ K₂) p q hnodup hcover hbound

/-- **Theorem T6.2 (Oblivious Stochastic Channel Invariance):**
    Under an oblivious Markov kernel K (output distribution independent of input x),
    pushforward total mass factors as totalMass * K x₀ y. -/
theorem pushforwardTotalMass_oblivious {W X Y : Type}
    (μ : List (W × X × Nat)) (K : Kernel X Y) (x₀ : X) (y : Y)
    (hobl : ObliviousKernel K) :
    pushforwardTotalMass μ K y = totalMass μ * K x₀ y := by
  unfold pushforwardTotalMass totalMass
  rw [← sum_map_mul_right]
  congr 1
  congr 1
  funext e
  rw [hobl e.2.1 x₀ y]

/-- Under an oblivious Markov kernel K, pushforward secret mass factors as priorSecretMass * K x₀ y. -/
theorem pushforwardSecretMass_oblivious {W X Y : Type}
    (sec : W → Bool) (μ : List (W × X × Nat)) (K : Kernel X Y) (x₀ : X) (y : Y) (s : Bool)
    (hobl : ObliviousKernel K) :
    pushforwardSecretMass sec μ K y s = priorSecretMass sec μ s * K x₀ y := by
  unfold pushforwardSecretMass priorSecretMass
  rw [← sum_map_mul_right]
  congr 1
  congr 1
  funext e
  rw [hobl e.2.1 x₀ y]

/-- **Theorem T6.2 (Oblivious Kernel Exact Posterior Invariance):**
    An oblivious stochastic channel preserves the exact prior ratio for every output y
    (zero Bayesian information gain). -/
theorem T6_2_oblivious_kernel {W X Y : Type}
    (sec : W → Bool) (μ : List (W × X × Nat)) (K : Kernel X Y) (x₀ : X)
    (hobl : ObliviousKernel K) :
    ∀ (y : Y) (s : Bool),
      pushforwardSecretMass sec μ K y s * totalMass μ =
      priorSecretMass sec μ s * pushforwardTotalMass μ K y := by
  intro y s
  rw [pushforwardSecretMass_oblivious sec μ K x₀ y s hobl]
  rw [pushforwardTotalMass_oblivious μ K x₀ y hobl]
  rw [Nat.mul_right_comm, Nat.mul_assoc]

/-- An oblivious stochastic channel preserves any prior posterior bound p/q. -/
theorem T6_2_oblivious_preserves_bound {W X Y : Type}
    (sec : W → Bool) (μ : List (W × X × Nat)) (K : Kernel X Y) (x₀ : X) (p q : Nat)
    (hobl : ObliviousKernel K)
    (hprior : ∀ s : Bool, priorSecretMass sec μ s * q ≤ totalMass μ * p) :
    PushforwardPosteriorBound sec μ K p q := by
  intro y s
  rw [pushforwardSecretMass_oblivious sec μ K x₀ y s hobl]
  rw [pushforwardTotalMass_oblivious μ K x₀ y hobl]
  calc
    priorSecretMass sec μ s * K x₀ y * q
        = (priorSecretMass sec μ s * q) * K x₀ y := by rw [Nat.mul_right_comm]
    _ ≤ (totalMass μ * p) * K x₀ y := Nat.mul_le_mul_right (K x₀ y) (hprior s)
    _ = totalMass μ * K x₀ y * p := by rw [Nat.mul_right_comm]

/-! ### Theorem T6.1: Stochastic Post-Processing / Noisy-Summary Leakage Counterexample -/

/-- Two-world uniform prior: secret = false (weight 1), secret = true (weight 1),
    both sharing the same public placeholder intermediate observation (). -/
def uniformTwoWorlds : List (Bool × Unit × Nat) :=
  [(false, (), 1), (true, (), 1)]

/-- Strictly randomized (full-support, row sum 4) LLM summarizer with 3/4 vs 1/4 phrasing bias:
    - when secret = true:  outputs token true with weight 3, token false with weight 1;
    - when secret = false: outputs token true with weight 1, token false with weight 3. -/
def biasedSummaryKernel : Bool → Bool → Nat
  | true, true   => 3
  | true, false  => 1
  | false, true  => 1
  | false, false => 3

/-- The biased randomized summarizer is genuinely row-stochastic (row sum 4 > 0) and full-support. -/
theorem biasedSummaryKernel_rowStochastic :
    RowStochastic [false, true] biasedSummaryKernel 4 ∧
    ∀ w y : Bool, biasedSummaryKernel w y > 0 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro x; cases x <;> decide
  · intro w y; cases w <;> cases y <;> decide

/-- Under the uniform two-world prior, the prior bound is exact 1/2. -/
theorem uniformTwoWorlds_prior_half :
    ∀ s : Bool, priorSecretMass id uniformTwoWorlds s * 2 ≤ totalMass uniformTwoWorlds * 1 := by
  intro s; cases s <;> decide

/-- **Theorem T6.1 (Stochastic Bias Leakage Counterexample):**
    A strictly randomized (full-support, temperature > 0) summarizer with 3/4 vs 1/4
    secret-dependent phrasing bias strictly violates the 1/2 prior posterior bound
    at output token true (exact posterior 3/4 > 1/2). Hence stochastic randomization
    alone does NOT guarantee noninterference. -/
theorem T6_1_stochastic_bias_leak :
    ¬ (biasedSecretMass id uniformTwoWorlds biasedSummaryKernel true true * 2 ≤
       biasedTotalMass uniformTwoWorlds biasedSummaryKernel true * 1) := by
  decide

/-- Non-uniform prior (3:1 favoring false) with a biased noisy timing/phrasing channel
    still breaches a 3/4 worst-case posterior budget (exact posterior 6/7 > 3/4). -/
def nonuniformTwoWorlds : List (Bool × Unit × Nat) :=
  [(false, (), 3), (true, (), 1)]

def timingJitterKernel : Bool → Bool → Nat
  | true, true   => 6
  | true, false  => 1
  | false, true  => 1
  | false, false => 6

theorem T6_1_nonuniform_prior_amplification :
    RowStochastic [false, true] timingJitterKernel 7 ∧
    (∀ s : Bool, priorSecretMass id nonuniformTwoWorlds s * 4 ≤ totalMass nonuniformTwoWorlds * 3) ∧
    ¬ (biasedSecretMass id nonuniformTwoWorlds timingJitterKernel false false * 4 ≤
       biasedTotalMass nonuniformTwoWorlds timingJitterKernel false * 3) := by
  refine ⟨⟨by decide, ?_⟩, ?_, ?_⟩
  · intro x; cases x <;> decide
  · intro s; cases s <;> decide
  · decide

end AC.Stochastic
