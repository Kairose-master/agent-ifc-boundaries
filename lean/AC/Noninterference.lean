/-
  AC.Noninterference — Theorem T1.2: Termination-Insensitive Noninterference (TINI)
  for the canonical IFC reference monitor, provenance-joined messages, and
  sender-metadata channels.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/
import AC.Lattice
import AC.SenderLeak
import AC.Ref

namespace AC.Noninterference

open AC
open AC.Level
open AC.SenderLeak
open AC.Ref

/-- Join of a list of provenance confidentiality labels. -/
def joinLabels (ls : List Level) : Level :=
  ls.foldr Level.join Level.pub

/-- Allowing every label in a list is equivalent to allowing their lattice join. -/
theorem labelsOk_iff_join (ls : List Level) (c : Level) :
    labelsOk ls c = true ↔ allow (joinLabels ls) c = true := by
  induction ls with
  | nil =>
    simp [labelsOk, joinLabels, allow, leq, rank]
  | cons a as ih =>
    constructor
    · intro h
      simp [labelsOk] at h
      have h_tail : allow (joinLabels as) c = true := ih.mp (by simpa [labelsOk] using h.2)
      simp only [joinLabels, List.foldr_cons, allow] at h_tail ⊢
      exact join_least h.1 h_tail
    · intro h
      simp only [joinLabels, List.foldr_cons] at h
      have hpair := allow_join h
      have htail : labelsOk as c = true := ih.mpr hpair.2
      simp only [labelsOk, List.all_cons, Bool.and_eq_true]
      exact ⟨hpair.1, htail⟩

/-- A message carrying sender identity, provenance labels, and an abstract payload. -/
structure TaggedMsg (α : Type) where
  sender : Sender
  labels : List Level
  payload : α
  deriving DecidableEq, Repr

/-- Effective confidentiality level of a provenance-tagged message. -/
def effectiveLevel {α : Type} (m : TaggedMsg α) : Level :=
  joinLabels m.labels

/-- Low projection of a message trace at recipient clearance c:
    keeps only messages whose provenance labels all flow to c. -/
def lowProject {α : Type} (c : Level) (t : List (TaggedMsg α)) : List (TaggedMsg α) :=
  t.filter (fun m => labelsOk m.labels c)

/-- Two traces are low-equivalent at clearance c iff their low projections agree. -/
def LowEquiv {α : Type} (c : Level) (t₁ t₂ : List (TaggedMsg α)) : Prop :=
  lowProject c t₁ = lowProject c t₂

theorem LowEquiv.refl {α : Type} (c : Level) (t : List (TaggedMsg α)) :
    LowEquiv c t t := rfl

theorem LowEquiv.symm {α : Type} {c : Level} {t₁ t₂ : List (TaggedMsg α)}
    (h : LowEquiv c t₁ t₂) : LowEquiv c t₂ t₁ := Eq.symm h

theorem LowEquiv.trans {α : Type} {c : Level} {t₁ t₂ t₃ : List (TaggedMsg α)}
    (h12 : LowEquiv c t₁ t₂) (h23 : LowEquiv c t₂ t₃) : LowEquiv c t₁ t₃ :=
  Eq.trans h12 h23

/-- Clearance monotonicity of low-projection: filtering at a higher clearance c₂
    and then at a lower clearance c₁ ≤ c₂ equals filtering directly at c₁. -/
theorem lowProject_monotone_filter {α : Type} {c₁ c₂ : Level}
    (hc : leq c₁ c₂ = true) (t : List (TaggedMsg α)) :
    lowProject c₁ (lowProject c₂ t) = lowProject c₁ t := by
  induction t with
  | nil => rfl
  | cons m ms ih =>
    unfold lowProject at ih ⊢
    cases h2 : labelsOk m.labels c₂ with
    | true =>
      cases h1 : labelsOk m.labels c₁ with
      | true => simp [h1, h2, ih]
      | false => simp [h1, h2, ih]
    | false =>
      have h1 : labelsOk m.labels c₁ = false := by
        cases h1' : labelsOk m.labels c₁ with
        | false => rfl
        | true =>
          have hj1 : allow (joinLabels m.labels) c₁ = true := (labelsOk_iff_join m.labels c₁).mp h1'
          have hj2 : allow (joinLabels m.labels) c₂ = true :=
            T1_4 (leq_refl (joinLabels m.labels)) hc hj1
          have h2' : labelsOk m.labels c₂ = true := (labelsOk_iff_join m.labels c₂).mpr hj2
          rw [h2] at h2'
          cases h2'
      simp [h1, h2, ih]

/-- **Clearance Monotonicity of Low-Equivalence:**
    Indistinguishability at a higher clearance c₂ implies indistinguishability at any
    lower clearance c₁ ≤ c₂. -/
theorem lowEquiv_antitone_clearance {α : Type} {c₁ c₂ : Level} {t₁ t₂ : List (TaggedMsg α)}
    (hc : leq c₁ c₂ = true) (h : LowEquiv c₂ t₁ t₂) : LowEquiv c₁ t₁ t₂ := by
  unfold LowEquiv at h ⊢
  rw [← lowProject_monotone_filter hc t₁, ← lowProject_monotone_filter hc t₂, h]

/-- Reference monitor delivery function at clearance c: admits a message iff its
    joined provenance level flows to c. -/
def monitorDeliver {α : Type} (c : Level) (t : List (TaggedMsg α)) : List (TaggedMsg α) :=
  t.filter (fun m => allow (effectiveLevel m) c)

/-- The join-based reference monitor agrees identically with lowProject. -/
theorem monitorDeliver_eq_lowProject {α : Type} (c : Level) (t : List (TaggedMsg α)) :
    monitorDeliver c t = lowProject c t := by
  unfold monitorDeliver lowProject
  apply List.filter_congr
  intro m _
  simp only [effectiveLevel]
  have hiff : (allow (joinLabels m.labels) c = true) ↔ (labelsOk m.labels c = true) :=
    (labelsOk_iff_join m.labels c).symm
  cases ha : allow (joinLabels m.labels) c <;> cases hb : labelsOk m.labels c
  · rfl
  · exfalso; have := hiff.mpr hb; rw [ha] at this; cases this
  · exfalso; have := hiff.mp ha; rw [hb] at this; cases this
  · rfl

/-- **Theorem T1.2 (Termination-Insensitive Noninterference of the Reference Monitor).**
    For any clearance c and any two message traces t₁, t₂ that are low-equivalent at c,
    the reference monitor delivers identical observable output traces. -/
theorem T1_2_TINI {α : Type} {c : Level} {t₁ t₂ : List (TaggedMsg α)}
    (h : LowEquiv c t₁ t₂) :
    monitorDeliver c t₁ = monitorDeliver c t₂ := by
  rw [monitorDeliver_eq_lowProject, monitorDeliver_eq_lowProject]
  exact h

/-- High-message insertion invariance: inserting any message containing at least one
    label not flowing to c leaves the delivered trace unchanged. -/
theorem T1_2_high_insertion_invariant {α : Type} (c : Level) (m : TaggedMsg α)
    (t : List (TaggedMsg α)) (hhigh : allow (effectiveLevel m) c = false) :
    monitorDeliver c (m :: t) = monitorDeliver c t := by
  simp [monitorDeliver, hhigh]

/-- Step-level events of a multi-step agent system: either a message emission or a
    silent internal step (stutter / non-delivery). -/
inductive StepEvent (α : Type) where
  | emit (m : TaggedMsg α)
  | silent
  deriving DecidableEq, Repr

/-- Extract the emitted messages from a run of step events. -/
def emittedMessages {α : Type} : List (StepEvent α) → List (TaggedMsg α)
  | [] => []
  | .silent :: rest => emittedMessages rest
  | .emit m :: rest => m :: emittedMessages rest

/-- Observable trace of a step run under the reference monitor at clearance c. -/
def observeRun {α : Type} (c : Level) (run : List (StepEvent α)) : List (TaggedMsg α) :=
  monitorDeliver c (emittedMessages run)

/-- Silent steps are completely unobservable (termination/stutter insensitivity). -/
theorem T1_2_silent_step_invariant {α : Type} (c : Level) (run : List (StepEvent α)) :
    observeRun c (.silent :: run) = observeRun c run := rfl

/-- **Theorem T1.2_run (Multi-Step TINI):**
    If two runs emit low-equivalent message traces at clearance c (regardless of
    interleaved silent steps or high-provenance messages), their monitored
    observations are identical. -/
theorem T1_2_run_TINI {α : Type} {c : Level} {r₁ r₂ : List (StepEvent α)}
    (h : LowEquiv c (emittedMessages r₁) (emittedMessages r₂)) :
    observeRun c r₁ = observeRun c r₂ :=
  T1_2_TINI h

/-- Leaky redaction monitor: replaces high payloads with a fixed public placeholder
    while still exposing which sender spoke. -/
def leakyRedactDeliver (c : Level) (placeholder : Nat) (t : List (TaggedMsg Nat)) :
    List (Sender × Nat) :=
  t.map (fun m =>
    if allow (effectiveLevel m) c then (m.sender, m.payload) else (m.sender, placeholder))

/-- **Theorem T1.2_sender_break:**
    Even when two traces are low-equivalent at Public clearance (both contain only
    Secret messages), a redaction monitor that preserves sender identity violates TINI. -/
theorem T1_2_sender_break :
    let mA : TaggedMsg Nat := { sender := .nova, labels := [Level.secret], payload := 0 }
    let mB : TaggedMsg Nat := { sender := .echo, labels := [Level.secret], payload := 0 }
    LowEquiv Level.pub [mA] [mB] ∧
    leakyRedactDeliver Level.pub 0 [mA] ≠ leakyRedactDeliver Level.pub 0 [mB] := by
  refine ⟨by unfold LowEquiv; decide, by decide⟩

/-- Oblivious sender-masked redaction: replaces both high payloads and sender identity
    with fixed schedule values, restoring TINI for equal-length traces. -/
def obliviousRedactDeliver (c : Level) (fixedSender : Sender) (placeholder : Nat)
    (t : List (TaggedMsg Nat)) : List (Sender × Nat) :=
  t.map (fun m =>
    if allow (effectiveLevel m) c then (fixedSender, m.payload) else (fixedSender, placeholder))

/-- **Theorem T1.2_oblivious_restores_TINI:**
    When every message in two equal-length traces is high (not flowing to c),
    oblivious redaction produces identical observations. -/
theorem T1_2_oblivious_restores_TINI (c : Level) (fixedSender : Sender) (placeholder : Nat)
    {t₁ t₂ : List (TaggedMsg Nat)}
    (hlen : t₁.length = t₂.length)
    (h1 : ∀ m ∈ t₁, allow (effectiveLevel m) c = false)
    (h2 : ∀ m ∈ t₂, allow (effectiveLevel m) c = false) :
    obliviousRedactDeliver c fixedSender placeholder t₁ =
    obliviousRedactDeliver c fixedSender placeholder t₂ := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases t₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx : allow (effectiveLevel x) c = false := h1 x (by simp)
      have hy : allow (effectiveLevel y) c = false := h2 y (by simp)
      simp only [obliviousRedactDeliver, List.map_cons, hx, hy]
      congr 1
      exact ih hlen (fun m hm => h1 m (by simp [hm])) (fun m hm => h2 m (by simp [hm]))

end AC.Noninterference
