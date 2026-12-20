/-
  AC.Lattice — confidentiality-level lattice and reference-monitor monotonicity.

  Level chain:  Public < Internal < Confidential < Secret.
  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

namespace AC

/-- Confidentiality levels of the canonical lattice. -/
inductive Level where
  | pub
  | internal
  | confidential
  | secret
  deriving DecidableEq, Repr

namespace Level

/-- Numeric rank of a level. -/
def rank : Level → Nat
  | pub => 0
  | internal => 1
  | confidential => 2
  | secret => 3

/-- Partial order: information may flow upward only. -/
def leq (a b : Level) : Bool := decide (rank a ≤ rank b)

/-- Least upper bound (join). -/
def join (a b : Level) : Level := if rank a ≤ rank b then b else a

/-- Greatest lower bound (meet). -/
def meet (a b : Level) : Level := if rank a ≤ rank b then a else b

theorem rank_injective {a b : Level} (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> simp_all [rank]

theorem rank_le_three (a : Level) : rank a ≤ 3 := by
  cases a <;> decide

/-- Reflexivity of ≤. -/
theorem leq_refl (a : Level) : leq a a = true := by
  simp [leq]

/-- Antisymmetry of ≤. -/
theorem leq_antisymm {a b : Level} (h1 : leq a b = true) (h2 : leq b a = true) : a = b := by
  simp [leq] at h1 h2
  exact rank_injective (Nat.le_antisymm h1 h2)

/-- Transitivity of ≤. -/
theorem leq_trans {a b c : Level} (h1 : leq a b = true) (h2 : leq b c = true) : leq a c = true := by
  simp [leq] at h1 h2 ⊢
  exact Nat.le_trans h1 h2

/-- The order is total (the levels form a chain). -/
theorem leq_total (a b : Level) : leq a b = true ∨ leq b a = true := by
  simp [leq]
  exact Nat.le_total _ _

/-- join is an upper bound of both arguments. -/
theorem leq_join_left (a b : Level) : leq a (join a b) = true := by
  cases a <;> cases b <;> decide

theorem leq_join_right (a b : Level) : leq b (join a b) = true := by
  cases a <;> cases b <;> decide

/-- join is the least upper bound. -/
theorem join_least {a b c : Level} (ha : leq a c = true) (hb : leq b c = true) :
    leq (join a b) c = true := by
  cases a <;> cases b <;> cases c <;> revert ha hb <;> decide

/-- meet is a lower bound of both arguments. -/
theorem meet_leq_left (a b : Level) : leq (meet a b) a = true := by
  cases a <;> cases b <;> decide

theorem meet_leq_right (a b : Level) : leq (meet a b) b = true := by
  cases a <;> cases b <;> decide

/-- meet is the greatest lower bound. -/
theorem meet_greatest {a b c : Level} (ha : leq c a = true) (hb : leq c b = true) :
    leq c (meet a b) = true := by
  cases a <;> cases b <;> cases c <;> revert ha hb <;> decide

theorem join_comm (a b : Level) : join a b = join b a := by
  cases a <;> cases b <;> decide

theorem meet_comm (a b : Level) : meet a b = meet b a := by
  cases a <;> cases b <;> decide

/-- Absorption laws. -/
theorem join_meet_absorb (a b : Level) : join a (meet a b) = a := by
  cases a <;> cases b <;> decide

theorem meet_join_absorb (a b : Level) : meet a (join a b) = a := by
  cases a <;> cases b <;> decide

/-- The scalar reference-monitor rule: a payload labelled p may be read by a
    principal cleared to c iff p ≤ c. -/
def allow (p c : Level) : Bool := leq p c

/-- Allowing a joined label implies allowing each component. -/
theorem allow_join {p q c : Level} (h : allow (join p q) c = true) :
    allow p c = true ∧ allow q c = true := by
  cases p <;> cases q <;> cases c <;> revert h <;> decide

/-- **Theorem T1.4 (Lattice Monotonicity of the reference monitor).**
    If payload₁ ≤ payload₂ and clearance₁ ≥ clearance₂, then
    allow(payload₂, clearance₂) = true implies allow(payload₁, clearance₁) = true. -/
theorem T1_4 {payload₁ payload₂ clearance₁ clearance₂ : Level}
    (hp : leq payload₁ payload₂ = true)
    (hc : leq clearance₂ clearance₁ = true)
    (hallow : allow payload₂ clearance₂ = true) :
    allow payload₁ clearance₁ = true := by
  simp [allow, leq] at hp hc hallow ⊢
  exact Nat.le_trans hp (Nat.le_trans hallow hc)

/-- Antitonicity in the payload label (special case of T1.4). -/
theorem allow_antitone_payload {p₁ p₂ c : Level} (hp : leq p₁ p₂ = true)
    (h : allow p₂ c = true) : allow p₁ c = true :=
  T1_4 hp (leq_refl c) h

/-- Monotonicity in the reader clearance (special case of T1.4). -/
theorem allow_monotone_clearance {p c₁ c₂ : Level} (hc : leq c₂ c₁ = true)
    (h : allow p c₂ = true) : allow p c₁ = true :=
  T1_4 (leq_refl p) hc h

end Level
end AC
