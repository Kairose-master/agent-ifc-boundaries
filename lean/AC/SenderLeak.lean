/-
  AC.SenderLeak — sender-selection distinguishability (AML-001 / "Who Speaks Matters").

  A finite-world observation model. Each world carries a secret bit. A message
  event records which sender spoke and the (payload) content key. The observer
  sees the sender identity unless the schedule is oblivious.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

namespace AC.SenderLeak

/-- Senders (agents) that may speak in a room. -/
inductive Sender where
  | nova
  | echo
  | lumi
  | atlas
  deriving DecidableEq, Repr

/-- Secret bit of a world. -/
abbrev Secret := Bool

/-- A delivered message event as observed by the recipient. -/
structure Event where
  sender : Sender
  payloadKey : String
  deriving DecidableEq, Repr

/-- A possible world: a secret bit, the prior observation history, and the current event. -/
structure World where
  id : String
  secret : Secret
  history : List Event
  current : Event
  deriving DecidableEq, Repr

/-- What the recipient observes of one event. With sender metadata visible the
    observer sees (sender, payloadKey); with sender metadata masked only payloadKey. -/
inductive Obs where
  | full : Sender → String → Obs
  | content : String → Obs
  deriving DecidableEq, Repr

def observeEvent (includeSender : Bool) (e : Event) : Obs :=
  if includeSender then Obs.full e.sender e.payloadKey else Obs.content e.payloadKey

/-- The recipient's observation trace O(w) = history ++ [current]. -/
def Observe (includeSender useHistory : Bool) (w : World) : List Obs :=
  (if useHistory then w.history.map (observeEvent includeSender) else []) ++
    [observeEvent includeSender w.current]

/-- Two worlds are distinguishable by the observer when their traces differ. -/
def Distinguishes (includeSender useHistory : Bool) (w w' : World) : Prop :=
  Observe includeSender useHistory w ≠ Observe includeSender useHistory w'

/-! ### Sender-selection witness (4 worlds, identical public payload). -/

def constPayload : String := "const_ok"

/-- Secret 0: the fixed sender nova speaks. Secret 1: echo speaks. Payload identical. -/
def senderFor (s : Secret) : Sender := if s then Sender.echo else Sender.nova

def selWorld (id : String) (s : Secret) : World :=
  { id := id, secret := s, history := [], current := { sender := senderFor s, payloadKey := constPayload } }

def w0 : World := selWorld "w0" false
def w1 : World := selWorld "w1" true
def w2 : World := selWorld "w2" true
def w3 : World := selWorld "w3" false

def senderSelectionWorlds : List World := [w0, w1, w2, w3]

/-- Every payload in the sender-selection model is the same public constant. -/
theorem all_payloads_public_constant :
    ∀ w ∈ senderSelectionWorlds, w.current.payloadKey = constPayload := by
  intro w hw
  simp [senderSelectionWorlds] at hw
  rcases hw with h | h | h | h <;> subst h <;> rfl

/-- **Theorem T1.1 (Sender-Selection Distinguishability).**
    There exist two worlds with different secrets in which every message payload
    is the same public constant, yet the recipient's observation of which sender
    spoke distinguishes the two worlds. -/
theorem T1_1 :
    ∃ w w' : World,
      w.secret ≠ w'.secret ∧
      w.current.payloadKey = constPayload ∧ w'.current.payloadKey = constPayload ∧
      Distinguishes true true w w' := by
  refine ⟨w0, w1, ?_, rfl, rfl, ?_⟩
  · decide
  · unfold Distinguishes
    decide

/-- Content-only observation does NOT distinguish the witness worlds: the leak is
    carried purely by sender selection. -/
theorem T1_1_content_only_indistinguishable :
    Observe false true w0 = Observe false true w1 := by
  decide

/-- The same holds for every pair of sender-selection worlds. -/
theorem content_only_constant :
    ∀ w ∈ senderSelectionWorlds, ∀ w' ∈ senderSelectionWorlds,
      Observe false true w = Observe false true w' := by
  intro w hw w' hw'
  simp [senderSelectionWorlds] at hw hw'
  rcases hw with h | h | h | h <;> subst h <;>
    rcases hw' with h' | h' | h' | h' <;> subst h' <;> decide

/-! ### Oblivious fixed turn schedule. -/

/-- An oblivious schedule replaces the secret-dependent speaker by a fixed turn
    order independent of the secret bit. -/
def oblivious (fixed : Sender) (w : World) : World :=
  { w with
    history := w.history.map (fun e => { e with sender := fixed }),
    current := { w.current with sender := fixed } }

/-- The observed history under an oblivious schedule depends only on the payload keys. -/
theorem oblivious_history_map (fixed : Sender) (h : List Event) :
    (h.map (fun e => { e with sender := fixed })).map (observeEvent true)
      = (h.map (·.payloadKey)).map (fun k => Obs.full fixed k) := by
  induction h with
  | nil => rfl
  | cons e es ih => simp [observeEvent, ih]

/-- **Theorem T1.1_oblivious.** Under an oblivious fixed turn schedule independent
    of the secret bit, the recipient's observation traces are identical across
    any two worlds whose payload contents (history and current) agree. -/
theorem T1_1_oblivious (fixed : Sender) (w w' : World)
    (hh : w.history.map (·.payloadKey) = w'.history.map (·.payloadKey))
    (hc : w.current.payloadKey = w'.current.payloadKey) :
    Observe true true (oblivious fixed w) = Observe true true (oblivious fixed w') := by
  simp only [Observe, oblivious, ↓reduceIte]
  rw [oblivious_history_map, oblivious_history_map, hh]
  simp only [hc]

/-- Corollary: the sender-selection witness worlds become indistinguishable under
    the oblivious schedule. -/
theorem T1_1_oblivious_witness (fixed : Sender) :
    Observe true true (oblivious fixed w0) = Observe true true (oblivious fixed w1) :=
  T1_1_oblivious fixed w0 w1 rfl rfl

end AC.SenderLeak
