/-
  AC.PosteriorBound — Theorem T1.3: Exact Finite-Distribution Posterior Bounds
  under Non-Uniform Priors and Joint Observation.

  All probability bounds are expressed over exact natural-number weights
  (non-uniform priors m : W → Nat) by cross-multiplication:
    P(secret = s | obs = o) ≤ num / den
      ⟺ classSecretMass(o, s) * den ≤ num * classMass(o).

  Proves:
  - Law of total probability within every observation class;
  - Zero posterior gain for oblivious (constant) observation channels under any prior;
  - Data-Processing Inequality: refining an observation (e.g., adding a second peer or
    metadata channel) can only increase worst-case posterior, so a joint posterior bound
    implies both marginal bounds;
  - Strict converse failure: two individually safe marginals (≤ 1/2) can jointly leak
    with posterior 1/1;
  - Exact bridge to AC.Ref.posteriorWithin for uniform world tables.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/
import AC.Ref

namespace AC.PosteriorBound

open AC.SenderLeak
open AC.Ref

/-- Total prior weight of a weighted list of worlds. -/
def mass {W : Type} : List (W × Nat) → Nat
  | [] => 0
  | (_, m) :: rest => m + mass rest

/-- Prior weight of worlds with secret = s. -/
def priorSecretMass {W : Type} (sec : W → Bool) (ws : List (W × Nat)) (s : Bool) : Nat :=
  mass (ws.filter (fun p => sec p.1 == s))

/-- Weight of the observation class { w | obs w = o }. -/
def classMass {W O : Type} [DecidableEq O] (obs : W → O) (ws : List (W × Nat)) (o : O) : Nat :=
  mass (ws.filter (fun p => decide (obs p.1 = o)))

/-- Weight of worlds in observation class o with secret = s. -/
def classSecretMass {W O : Type} [DecidableEq O] (obs : W → O) (sec : W → Bool)
    (ws : List (W × Nat)) (o : O) (s : Bool) : Nat :=
  mass (ws.filter (fun p => decide (obs p.1 = o) && (sec p.1 == s)))

/-- Exact worst-case posterior bound: for every observation o and secret bit s,
    P(secret = s | obs = o) ≤ num / den. -/
def PosteriorBound {W O : Type} [DecidableEq O] (obs : W → O) (sec : W → Bool)
    (ws : List (W × Nat)) (num den : Nat) : Prop :=
  ∀ (o : O) (s : Bool), classSecretMass obs sec ws o s * den ≤ num * classMass obs ws o

/-- Mass of a filtered list is monotone in the predicate. -/
theorem mass_filter_le_of_imp {W : Type} {p q : W × Nat → Bool}
    (h : ∀ x, p x = true → q x = true) (ws : List (W × Nat)) :
    mass (ws.filter p) ≤ mass (ws.filter q) := by
  induction ws with
  | nil => simp [mass]
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => simp [hp, hq, ih]
      | true =>
        simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, mass]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
    | true =>
      have hq : q x = true := h x hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, mass]
      exact Nat.add_le_add_left ih x.2

/-- Mass splits additively over a boolean predicate and its negation. -/
theorem mass_filter_add_not {W : Type} (p : W × Nat → Bool) (ws : List (W × Nat)) :
    mass (ws.filter p) + mass (ws.filter (fun x => !p x)) = mass ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mass]
      omega
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte, mass]
      omega

/-- **Posterior ≤ 1:** For any observation class o and secret s,
    classSecretMass ≤ classMass. -/
theorem classSecretMass_le_classMass {W O : Type} [DecidableEq O]
    (obs : W → O) (sec : W → Bool) (ws : List (W × Nat)) (o : O) (s : Bool) :
    classSecretMass obs sec ws o s ≤ classMass obs ws o := by
  unfold classSecretMass classMass
  apply mass_filter_le_of_imp
  intro x hx
  simp only [Bool.and_eq_true] at hx
  exact hx.1

/-- **Law of Total Probability inside every observation class:**
    classSecretMass(o, true) + classSecretMass(o, false) = classMass(o). -/
theorem classSecretMass_partition {W O : Type} [DecidableEq O]
    (obs : W → O) (sec : W → Bool) (ws : List (W × Nat)) (o : O) :
    classSecretMass obs sec ws o true + classSecretMass obs sec ws o false =
    classMass obs ws o := by
  unfold classSecretMass classMass
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    cases ho : decide (obs x.1 = o) with
    | false =>
      simp only [List.filter_cons, ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      cases hs : sec x.1 with
      | true =>
        have hf : (true == false) = false := rfl
        simp only [List.filter_cons, ho, hs, Bool.true_and, beq_self_eq_true, hf, Bool.false_eq_true, ↓reduceIte, mass]
        omega
      | false =>
        have hf : (false == true) = false := rfl
        simp only [List.filter_cons, ho, hs, Bool.true_and, beq_self_eq_true, hf, Bool.false_eq_true, ↓reduceIte, mass]
        omega

/-- **Threshold Monotonicity:** Raising the numerator or lowering the denominator
    preserves PosteriorBound. -/
theorem posteriorBound_monotone_threshold {W O : Type} [DecidableEq O]
    {obs : W → O} {sec : W → Bool} {ws : List (W × Nat)} {num₁ num₂ den₁ den₂ : Nat}
    (hnum : num₁ ≤ num₂) (hden : den₂ ≤ den₁)
    (h : PosteriorBound obs sec ws num₁ den₁) :
    PosteriorBound obs sec ws num₂ den₂ := by
  intro o s
  have h0 := h o s
  have h1 : classSecretMass obs sec ws o s * den₂ ≤ classSecretMass obs sec ws o s * den₁ :=
    Nat.mul_le_mul_left _ hden
  have h2 : num₁ * classMass obs ws o ≤ num₂ * classMass obs ws o :=
    Nat.mul_le_mul_right _ hnum
  exact Nat.le_trans h1 (Nat.le_trans h0 h2)

/-- Helper: when obs is constant c on all elements of ws, filtering by obs = c keeps all of ws. -/
private theorem filter_const_eq {W O : Type} [DecidableEq O]
    {obs : W → O} {c : O} {ws : List (W × Nat)}
    (hconst : ∀ p ∈ ws, obs p.1 = c) :
    ws.filter (fun p => decide (obs p.1 = c)) = ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have hx : obs x.1 = c := hconst x (by simp)
    simp only [List.filter_cons, hx, decide_true, ↓reduceIte]
    congr 1
    exact ih (fun p hp => hconst p (by simp [hp]))

/-- Helper: when obs is constant c on ws, classSecretMass at c equals priorSecretMass. -/
private theorem classSecretMass_const_eq {W O : Type} [DecidableEq O]
    {obs : W → O} {sec : W → Bool} {c : O} {ws : List (W × Nat)}
    (hconst : ∀ p ∈ ws, obs p.1 = c) (s : Bool) :
    classSecretMass obs sec ws c s = priorSecretMass sec ws s := by
  unfold classSecretMass priorSecretMass
  congr 1
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have hx : obs x.1 = c := hconst x (by simp)
    simp only [List.filter_cons, hx, decide_true, Bool.true_and]
    cases hs : (sec x.1 == s) with
    | true =>
      simp only [↓reduceIte]
      congr 1
      exact ih (fun p hp => hconst p (by simp [hp]))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun p hp => hconst p (by simp [hp]))

/-- Helper: when obs is constant c on ws and o ≠ c, classSecretMass at o is 0. -/
private theorem classSecretMass_const_ne {W O : Type} [DecidableEq O]
    {obs : W → O} {sec : W → Bool} {c o : O} {ws : List (W × Nat)}
    (hconst : ∀ p ∈ ws, obs p.1 = c) (hne : o ≠ c) (s : Bool) :
    classSecretMass obs sec ws o s = 0 := by
  unfold classSecretMass
  have hnil : ws.filter (fun p => decide (obs p.1 = o) && (sec p.1 == s)) = [] := by
    induction ws with
    | nil => rfl
    | cons x xs ih =>
      have hx : obs x.1 = c := hconst x (by simp)
      have hne' : obs x.1 ≠ o := by rw [hx]; exact hne.symm
      simp only [List.filter_cons, decide_eq_false hne', Bool.false_and]
      exact ih (fun p hp => hconst p (by simp [hp]))
  rw [hnil]
  rfl

/-- **Theorem T1.3_oblivious (Zero Posterior Gain under Arbitrary Non-Uniform Priors):**
    If an observation channel obs is constant on all worlds in ws (e.g., an oblivious
    fixed schedule), then PosteriorBound holds iff the prior itself satisfies the bound. -/
theorem T1_3_oblivious {W O : Type} [DecidableEq O]
    {obs : W → O} {sec : W → Bool} {ws : List (W × Nat)} {c : O} {num den : Nat}
    (hconst : ∀ p ∈ ws, obs p.1 = c) :
    PosteriorBound obs sec ws num den ↔
    (∀ s : Bool, priorSecretMass sec ws s * den ≤ num * mass ws) := by
  constructor
  · intro h s
    have hc := h c s
    rw [classSecretMass_const_eq hconst s] at hc
    unfold classMass at hc
    rw [filter_const_eq hconst] at hc
    exact hc
  · intro hprior o s
    by_cases ho : o = c
    · subst ho
      rw [classSecretMass_const_eq hconst s]
      unfold classMass
      rw [filter_const_eq hconst]
      exact hprior s
    · rw [classSecretMass_const_ne hconst ho s]
      simp

/-- Splitting a weighted list by an auxiliary predicate preserves classMass additively. -/
private theorem mass_split_by_obs {W O₂ : Type} [DecidableEq O₂]
    (obs₂ : W → O₂) (ws : List (W × Nat)) (q : W × Nat → Bool) (o₂ : O₂) :
    mass ((ws.filter (fun p => decide (obs₂ p.1 = o₂))).filter q) +
    mass ((ws.filter (fun p => !decide (obs₂ p.1 = o₂))).filter q) =
    mass (ws.filter q) := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    cases ho : decide (obs₂ x.1 = o₂) with
    | true =>
      cases hq : q x with
      | true =>
        simp only [List.filter_cons, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq, mass]
        omega
      | false =>
        simp only [List.filter_cons, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq]
        exact ih
    | false =>
      cases hq : q x with
      | true =>
        simp only [List.filter_cons, ho, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hq, mass]
        omega
      | false =>
        simp only [List.filter_cons, ho, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hq]
        exact ih

/-- General bound preservation when a list is partitioned by finer observation classes obs₂. -/
private theorem bound_of_refinement_aux {W O₁ O₂ : Type} [DecidableEq O₁] [DecidableEq O₂]
    (obs₁ : W → O₁) (obs₂ : W → O₂) (f : O₂ → O₁) (sec : W → Bool)
    (hf : ∀ w, obs₁ w = f (obs₂ w))
    (o₁ : O₁) (s : Bool) (num den : Nat) :
    ∀ (ws : List (W × Nat)),
      (∀ o₂, classSecretMass obs₂ sec ws o₂ s * den ≤ num * classMass obs₂ ws o₂) →
      classSecretMass obs₁ sec ws o₁ s * den ≤ num * classMass obs₁ ws o₁ := by
  intro ws
  suffices h : ∀ n (ws : List (W × Nat)), ws.length ≤ n →
      (∀ o₂, classSecretMass obs₂ sec ws o₂ s * den ≤ num * classMass obs₂ ws o₂) →
      classSecretMass obs₁ sec ws o₁ s * den ≤ num * classMass obs₁ ws o₁ by
    exact h ws.length ws (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro ws hlen _
    cases ws with
    | nil => simp [classSecretMass, classMass, mass]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ws hlen hbound
    cases ws with
    | nil => simp [classSecretMass, classMass, mass]
    | cons x xs =>
      let o₂₀ := obs₂ x.1
      let wsEq := (x :: xs).filter (fun p => decide (obs₂ p.1 = o₂₀))
      let wsNe := (x :: xs).filter (fun p => !decide (obs₂ p.1 = o₂₀))
      have hne_len : wsNe.length ≤ n := by
        have hdrop : wsNe = xs.filter (fun p => !decide (obs₂ p.1 = o₂₀)) := by
          simp [wsNe, o₂₀]
        rw [hdrop]
        have hfl : (xs.filter (fun p => !decide (obs₂ p.1 = o₂₀))).length ≤ xs.length :=
          List.length_filter_le _ _
        simp only [List.length_cons] at hlen
        omega
      have hbound_ne : ∀ o₂, classSecretMass obs₂ sec wsNe o₂ s * den ≤ num * classMass obs₂ wsNe o₂ := by
        intro o₂
        by_cases heq : o₂ = o₂₀
        · subst heq
          have hzero : classSecretMass obs₂ sec wsNe o₂₀ s = 0 := by
            unfold classSecretMass
            have hnil : wsNe.filter (fun p => decide (obs₂ p.1 = o₂₀) && (sec p.1 == s)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp
              simp only [wsNe, List.mem_filter, Bool.not_eq_true'] at hp
              simp [hp.2]
            rw [hnil]; rfl
          rw [hzero]; simp
        · have hsm : classSecretMass obs₂ sec wsNe o₂ s = classSecretMass obs₂ sec (x :: xs) o₂ s := by
            unfold classSecretMass
            congr 1
            rw [List.filter_filter]
            apply List.filter_congr
            intro p _
            cases h1 : decide (obs₂ p.1 = o₂) with
            | false => simp
            | true =>
              have hp1 : obs₂ p.1 = o₂ := of_decide_eq_true h1
              have hp2 : obs₂ p.1 ≠ o₂₀ := by rw [hp1]; exact heq
              simp [hp2]
          have hcm : classMass obs₂ wsNe o₂ = classMass obs₂ (x :: xs) o₂ := by
            unfold classMass
            congr 1
            rw [List.filter_filter]
            apply List.filter_congr
            intro p _
            cases h1 : decide (obs₂ p.1 = o₂) with
            | false => simp
            | true =>
              have hp1 : obs₂ p.1 = o₂ := of_decide_eq_true h1
              have hp2 : obs₂ p.1 ≠ o₂₀ := by rw [hp1]; exact heq
              simp [hp2]
          rw [hsm, hcm]
          exact hbound o₂
      have ih_ne := ih wsNe hne_len hbound_ne
      have hpart_sec :
          classSecretMass obs₁ sec wsEq o₁ s + classSecretMass obs₁ sec wsNe o₁ s =
          classSecretMass obs₁ sec (x :: xs) o₁ s :=
        mass_split_by_obs obs₂ (x :: xs) (fun p => decide (obs₁ p.1 = o₁) && (sec p.1 == s)) o₂₀
      have hpart_cls :
          classMass obs₁ wsEq o₁ + classMass obs₁ wsNe o₁ =
          classMass obs₁ (x :: xs) o₁ :=
        mass_split_by_obs obs₂ (x :: xs) (fun p => decide (obs₁ p.1 = o₁)) o₂₀
      have hbound_eq : classSecretMass obs₁ sec wsEq o₁ s * den ≤ num * classMass obs₁ wsEq o₁ := by
        by_cases hfo : f o₂₀ = o₁
        · have hsm : classSecretMass obs₁ sec wsEq o₁ s = classSecretMass obs₂ sec (x :: xs) o₂₀ s := by
            unfold classSecretMass
            congr 1
            rw [List.filter_filter]
            apply List.filter_congr
            intro p _
            cases h2 : decide (obs₂ p.1 = o₂₀) with
            | false => simp
            | true =>
              have hp2 : obs₂ p.1 = o₂₀ := of_decide_eq_true h2
              have hp1 : obs₁ p.1 = o₁ := by rw [hf, hp2, hfo]
              simp [hp1]
          have hcm : classMass obs₁ wsEq o₁ = classMass obs₂ (x :: xs) o₂₀ := by
            unfold classMass
            congr 1
            rw [List.filter_filter]
            apply List.filter_congr
            intro p _
            cases h2 : decide (obs₂ p.1 = o₂₀) with
            | false => simp
            | true =>
              have hp2 : obs₂ p.1 = o₂₀ := of_decide_eq_true h2
              have hp1 : obs₁ p.1 = o₁ := by rw [hf, hp2, hfo]
              simp [hp1]
          rw [hsm, hcm]
          exact hbound o₂₀
        · have hzero : classSecretMass obs₁ sec wsEq o₁ s = 0 := by
            unfold classSecretMass
            have hnil : wsEq.filter (fun p => decide (obs₁ p.1 = o₁) && (sec p.1 == s)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp
              simp only [wsEq, List.mem_filter, decide_eq_true_eq] at hp
              have hne1 : obs₁ p.1 ≠ o₁ := by rw [hf, hp.2]; exact hfo
              simp [hne1]
            rw [hnil]; rfl
          rw [hzero]; simp
      rw [← hpart_sec, ← hpart_cls, Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add hbound_eq ih_ne

/-- **Theorem T1.3_data_processing (Finite-Distribution Data-Processing Inequality):**
    If obs₁ is a deterministic function of obs₂ (obs₁ = f ∘ obs₂), then any
    worst-case posterior bound satisfied by the finer observation obs₂ is
    automatically satisfied by the coarser observation obs₁, for EVERY non-uniform
    prior ws. -/
theorem T1_3_data_processing {W O₁ O₂ : Type} [DecidableEq O₁] [DecidableEq O₂]
    {obs₁ : W → O₁} {obs₂ : W → O₂} (f : O₂ → O₁) {sec : W → Bool}
    {ws : List (W × Nat)} {num den : Nat}
    (hf : ∀ w, obs₁ w = f (obs₂ w))
    (h : PosteriorBound obs₂ sec ws num den) :
    PosteriorBound obs₁ sec ws num den := by
  intro o₁ s
  exact bound_of_refinement_aux obs₁ obs₂ f sec hf o₁ s num den ws (fun o₂ => h o₂ s)

/-- **Corollary T1.3_joint_dominates_marginals:**
    If the joint observation (obs₁, obs₂) satisfies PosteriorBound num/den under any
    non-uniform prior ws, then BOTH individual marginal observations obs₁ and obs₂
    satisfy PosteriorBound num/den. -/
theorem T1_3_joint_dominates_marginals {W O₁ O₂ : Type} [DecidableEq O₁] [DecidableEq O₂]
    {obs₁ : W → O₁} {obs₂ : W → O₂} {sec : W → Bool}
    {ws : List (W × Nat)} {num den : Nat}
    (h : PosteriorBound (fun w => (obs₁ w, obs₂ w)) sec ws num den) :
    PosteriorBound obs₁ sec ws num den ∧ PosteriorBound obs₂ sec ws num den :=
  ⟨T1_3_data_processing Prod.fst (fun _ => rfl) h,
   T1_3_data_processing Prod.snd (fun _ => rfl) h⟩

/-- Four-world XOR parity witness for joint-observation failure. -/
private def xorWorlds : List ((Bool × Bool) × Nat) :=
  [((false, false), 1), ((false, true), 1), ((true, false), 1), ((true, true), 1)]

private def xorSecret (w : Bool × Bool) : Bool := xor w.1 w.2

/-- **Theorem T1.3_marginal_not_sufficient (Joint-Observation Counterexample):**
    The converse of T1.3_joint_dominates_marginals is FALSE: there exist two
    observations obs₁, obs₂ that each satisfy the 1/2 posterior bound individually,
    yet their joint observation (obs₁, obs₂) violates the 1/2 bound (posterior 1/1). -/
theorem T1_3_marginal_not_sufficient :
    PosteriorBound Prod.fst xorSecret xorWorlds 1 2 ∧
    PosteriorBound Prod.snd xorSecret xorWorlds 1 2 ∧
    ¬ PosteriorBound (fun w : Bool × Bool => (w.1, w.2)) xorSecret xorWorlds 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro o s; cases o <;> cases s <;> decide
  · intro o s; cases o <;> cases s <;> decide
  · intro h
    have h0 := h (false, false) false
    have hfalse : ¬ (classSecretMass (fun w : Bool × Bool => (w.1, w.2)) xorSecret xorWorlds (false, false) false * 2 ≤
                     1 * classMass (fun w : Bool × Bool => (w.1, w.2)) xorWorlds (false, false)) := by
      decide
    exact hfalse h0

/-- Uniform unit-weight embedding of an unweighted world list. -/
def uniform {W : Type} (ws : List W) : List (W × Nat) :=
  ws.map (fun w => (w, 1))

private theorem mass_uniform_filter {W : Type} (p : W → Bool) (ws : List W) :
    mass ((uniform ws).filter (fun x => p x.1)) = (ws.filter p).length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    cases hp : p w with
    | true =>
      simp only [uniform, List.map_cons, List.filter_cons, hp, ↓reduceIte, mass, List.length_cons] at ih ⊢
      omega
    | false =>
      simp only [uniform, List.map_cons, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

/-- **Theorem T1.3_bridge_Ref:**
    On any unweighted world table ws, AC.Ref.posteriorWithin agrees with
    PosteriorBound on uniform ws. -/
theorem T1_3_bridge_Ref (inc useH : Bool) (ws : List World) (num den : Nat) :
    posteriorWithin inc useH ws num den = true ↔
    PosteriorBound (Observe inc useH) World.secret (uniform ws) num den := by
  constructor
  · intro h o s
    by_cases hex : ∃ w ∈ ws, Observe inc useH w = o
    · rcases hex with ⟨w, hw, rfl⟩
      unfold posteriorWithin at h
      simp only [List.all_eq_true] at h
      have hw' := h w hw
      have hs : s ∈ [false, true] := by cases s <;> simp
      have hdec := hw' s hs
      simp only [decide_eq_true_eq] at hdec
      unfold classSecretMass classMass
      rw [mass_uniform_filter (fun x => decide (Observe inc useH x = Observe inc useH w) && (x.secret == s)) ws]
      rw [mass_uniform_filter (fun x => decide (Observe inc useH x = Observe inc useH w)) ws]
      exact hdec
    · have hzero : classSecretMass (Observe inc useH) World.secret (uniform ws) o s = 0 := by
        unfold classSecretMass
        rw [mass_uniform_filter (fun x => decide (Observe inc useH x = o) && (x.secret == s)) ws]
        have hnil : ws.filter (fun x => decide (Observe inc useH x = o) && (x.secret == s)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro w hw
          have hne : Observe inc useH w ≠ o := fun heq => hex ⟨w, hw, heq⟩
          simp [hne]
        rw [hnil]; rfl
      rw [hzero]; simp
  · intro h
    unfold posteriorWithin
    simp only [List.all_eq_true]
    intro w _ s _
    have hb := h (Observe inc useH w) s
    unfold classSecretMass classMass at hb
    rw [mass_uniform_filter (fun x => decide (Observe inc useH x = Observe inc useH w) && (x.secret == s)) ws] at hb
    rw [mass_uniform_filter (fun x => decide (Observe inc useH x = Observe inc useH w)) ws] at hb
    exact decide_eq_true hb

end AC.PosteriorBound
