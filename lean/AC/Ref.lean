/-
  AC.Ref — canonical reference semantics allowRef tying AC.Lattice and
  AC.SenderLeak together.

  Allow(payload, sender, recipient, H, G) holds iff
    (1) every payload label of the joined inputs flows to the recipient clearance, and
    (2) the worst-case posterior over the observation classes of the finite world
        model does not exceed the policy threshold.

  Posteriors are compared exactly by cross-multiplication, so no floating point
  or rational arithmetic is needed.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/
import AC.Lattice
import AC.SenderLeak

namespace AC.Ref

open AC.Level
open AC.SenderLeak

/-- Label check: every joined input label is readable at the clearance. -/
def labelsOk (labels : List Level) (clearance : Level) : Bool :=
  labels.all (fun l => allow l clearance)

/-- Count worlds whose observation trace equals the given trace. -/
def classCount (inc useH : Bool) (ws : List World) (o : List Obs) : Nat :=
  (ws.filter (fun w => decide (Observe inc useH w = o))).length

/-- Count worlds in an observation class whose secret equals s. -/
def classSecretCount (inc useH : Bool) (ws : List World) (o : List Obs) (s : Secret) : Nat :=
  (ws.filter (fun w => decide (Observe inc useH w = o) && w.secret == s)).length

/-- Worst-case posterior ≤ threshold, with threshold given as num/den.
    For every observation class o and secret s:
      count(o, s) / count(o) ≤ num/den, i.e. count(o, s) * den ≤ num * count(o). -/
def posteriorWithin (inc useH : Bool) (ws : List World) (num den : Nat) : Bool :=
  ws.all (fun w =>
    let o := Observe inc useH w
    [false, true].all (fun s =>
      decide (classSecretCount inc useH ws o s * den ≤ num * classCount inc useH ws o)))

/-- Canonical reference monitor Allow(payload, sender, recipient, H, G). -/
def allowRef (labels : List Level) (clearance : Level)
    (inc useH : Bool) (ws : List World) (num den : Nat) : Bool :=
  labelsOk labels clearance && posteriorWithin inc useH ws num den

/-- allowRef implies the label check. -/
theorem allowRef_labels {labels : List Level} {clearance : Level} {inc useH : Bool}
    {ws : List World} {num den : Nat}
    (h : allowRef labels clearance inc useH ws num den = true) :
    labelsOk labels clearance = true := by
  simp [allowRef] at h
  exact h.1

/-- allowRef implies the observation bound. -/
theorem allowRef_posterior {labels : List Level} {clearance : Level} {inc useH : Bool}
    {ws : List World} {num den : Nat}
    (h : allowRef labels clearance inc useH ws num den = true) :
    posteriorWithin inc useH ws num den = true := by
  simp [allowRef] at h
  exact h.2

/-- Pointwise ordering of two label lists (same length). -/
inductive PointwiseLe : List Level → List Level → Prop where
  | nil : PointwiseLe [] []
  | cons {a b : Level} {as bs : List Level} :
      leq a b = true → PointwiseLe as bs → PointwiseLe (a :: as) (b :: bs)

/-- T1.4 lifted to the label check: lowering labels and raising clearance preserves it. -/
theorem labelsOk_monotone {l₁ l₂ : List Level} {c₁ c₂ : Level}
    (hl : PointwiseLe l₁ l₂)
    (hc : leq c₂ c₁ = true)
    (h : labelsOk l₂ c₂ = true) : labelsOk l₁ c₁ = true := by
  induction hl with
  | nil => simp [labelsOk]
  | cons hab _ ih =>
    simp [labelsOk] at h ⊢
    exact ⟨T1_4 hab hc h.1, by simpa [labelsOk] using ih (by simpa [labelsOk] using h.2)⟩

/-- **Theorem T1.4_ref (monotonicity of the canonical reference semantics).**
    If each label of payload₁ is ≤ the corresponding label of payload₂, the
    clearance of recipient₁ is ≥ that of recipient₂, and the observation model is
    unchanged, then allowRef for payload₂/recipient₂ implies allowRef for
    payload₁/recipient₁. -/
theorem T1_4_ref {l₁ l₂ : List Level} {c₁ c₂ : Level} {inc useH : Bool}
    {ws : List World} {num den : Nat}
    (hl : PointwiseLe l₁ l₂)
    (hc : leq c₂ c₁ = true)
    (h : allowRef l₂ c₂ inc useH ws num den = true) :
    allowRef l₁ c₁ inc useH ws num den = true := by
  simp [allowRef] at h ⊢
  exact ⟨labelsOk_monotone hl hc h.1, h.2⟩

/-- Worlds are indistinguishable to the observer iff their traces agree. -/
def Indistinguishable (inc useH : Bool) (w w' : World) : Prop :=
  Observe inc useH w = Observe inc useH w'

/-- **Theorem T1.1_ref.** In the sender-selection model all payloads are the public
    constant, the label check at Public clearance passes, yet with sender metadata
    visible the witness worlds are distinguishable, so sender selection leaks even
    when the content gate allows. -/
theorem T1_1_ref :
    labelsOk [Level.pub] Level.pub = true ∧
    w0.secret ≠ w1.secret ∧
    ¬ Indistinguishable true true w0 w1 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold Indistinguishable
  decide

/-- Under the oblivious schedule, the witness worlds are indistinguishable, and
    the reference monitor's content label check is unchanged. -/
theorem T1_1_ref_oblivious (fixed : Sender) :
    Indistinguishable true true (oblivious fixed w0) (oblivious fixed w1) :=
  T1_1_oblivious_witness fixed

/-- The sender-selection world table violates the 1/2 posterior bound when the
    sender is visible: some class has posterior 1. -/
theorem sender_selection_exceeds_half :
    posteriorWithin true true senderSelectionWorlds 1 2 = false := by
  decide

/-- With sender metadata masked, the same table satisfies the 1/2 bound. -/
theorem sender_selection_content_within_half :
    posteriorWithin false true senderSelectionWorlds 1 2 = true := by
  decide

/-- Consequently the canonical reference monitor denies the sender-selection
    witness when sender metadata is visible, and allows it when masked. -/
theorem allowRef_sender_selection :
    allowRef [Level.pub] Level.pub true true senderSelectionWorlds 1 2 = false ∧
    allowRef [Level.pub] Level.pub false true senderSelectionWorlds 1 2 = true := by
  decide

end AC.Ref
