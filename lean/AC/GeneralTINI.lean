/-
  AC.GeneralTINI — Theorem T1.5: General Necessary & Sufficient Characterization
  of Multi-Principal Room TINI over Arbitrary Spaces and Arbitrary Trace Lengths.

  Unlike finite-world enumeration (e.g., fixed 4-world case checks), every theorem in
  this module is universally quantified over:
    - an arbitrary secret space S : Type,
    - an arbitrary principal / sender space P : Type,
    - an arbitrary message payload space M : Type,
    - an arbitrary confidentiality label space L : Type and clearance space C : Type,
    - an arbitrary clearance policy allowed : L → C → Bool,
    - arbitrary finite trace lengths (List) and arbitrary interleavings of allowed
      and disallowed (high) steps.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

namespace AC.GeneralTINI

/-- A single message step in a multi-principal agent room. -/
structure RoomStep (P L M : Type) where
  sender : P
  label : L
  payload : M
  deriving DecidableEq, Repr

/-- An arbitrary-length finite trace of room steps. -/
abbrev RoomTrace (P L M : Type) := List (RoomStep P L M)

/-- Filter a room trace to only the steps whose label is allowed at clearance c. -/
def filterAllowed {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t : RoomTrace P L M) : RoomTrace P L M :=
  t.filter (fun st => allowed st.label c)

/-- Payload-only observation of allowed steps at clearance c. -/
def observePayload {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t : RoomTrace P L M) : List M :=
  (filterAllowed allowed c t).map RoomStep.payload

/-- Sender-schedule observation of allowed steps at clearance c. -/
def observeSenders {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t : RoomTrace P L M) : List P :=
  (filterAllowed allowed c t).map RoomStep.sender

/-- Joint (sender, payload) observation of allowed steps at clearance c. -/
def observeWithSender {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t : RoomTrace P L M) : List (P × M) :=
  (filterAllowed allowed c t).map (fun st => (st.sender, st.payload))

/-- Payload-only TINI: allowed payload traces are independent of the secret s : S. -/
def PayloadTINI {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M) : Prop :=
  ∀ s₁ s₂ : S, observePayload allowed c (run s₁) = observePayload allowed c (run s₂)

/-- Secret-independent (oblivious) sender schedule: the sequence of senders of
    allowed steps is independent of the secret s : S. -/
def ObliviousSenderSchedule {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M) : Prop :=
  ∀ s₁ s₂ : S, observeSenders allowed c (run s₁) = observeSenders allowed c (run s₂)

/-- Full multi-principal room TINI with visible sender metadata: the joint
    (sender, payload) trace of allowed steps is independent of the secret s : S. -/
def RoomTINI {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M) : Prop :=
  ∀ s₁ s₂ : S, observeWithSender allowed c (run s₁) = observeWithSender allowed c (run s₂)

/-! ### Structural Decomposition of Joint Observation -/

theorem map_fst_observeWithSender {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t : RoomTrace P L M) :
    (observeWithSender allowed c t).map Prod.fst = observeSenders allowed c t := by
  unfold observeWithSender observeSenders
  rw [List.map_map]
  rfl

theorem map_snd_observeWithSender {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t : RoomTrace P L M) :
    (observeWithSender allowed c t).map Prod.snd = observePayload allowed c t := by
  unfold observeWithSender observePayload
  rw [List.map_map]
  rfl

private theorem list_map_pair_eq_zip {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ xs : List α, xs.map (fun x => (f x, g x)) = (xs.map f).zip (xs.map g)
  | [] => rfl
  | x :: xs => by
    simp [list_map_pair_eq_zip f g xs]

theorem observeWithSender_eq_zip {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t : RoomTrace P L M) :
    observeWithSender allowed c t =
      (observeSenders allowed c t).zip (observePayload allowed c t) := by
  unfold observeWithSender observeSenders observePayload
  exact list_map_pair_eq_zip RoomStep.sender RoomStep.payload (filterAllowed allowed c t)

theorem observeWithSender_eq_iff {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t₁ t₂ : RoomTrace P L M) :
    observeWithSender allowed c t₁ = observeWithSender allowed c t₂ ↔
      (observeSenders allowed c t₁ = observeSenders allowed c t₂ ∧
       observePayload allowed c t₁ = observePayload allowed c t₂) := by
  constructor
  · intro h
    constructor
    · have h1 := congrArg (List.map Prod.fst) h
      simpa [map_fst_observeWithSender] using h1
    · have h2 := congrArg (List.map Prod.snd) h
      simpa [map_snd_observeWithSender] using h2
  · rintro ⟨hs, hp⟩
    rw [observeWithSender_eq_zip, observeWithSender_eq_zip, hs, hp]

/-! ### Main General Necessary & Sufficient Characterization (T1.5) -/

/-- **Unconditional Decomposition Theorem:**
    Multi-principal room TINI with visible sender metadata holds if and only if
    both payload TINI and secret-independent (oblivious) sender scheduling hold. -/
theorem T1_general_tini_iff_payload_and_oblivious
    {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M) :
    RoomTINI allowed c run ↔
      (PayloadTINI allowed c run ∧ ObliviousSenderSchedule allowed c run) := by
  unfold RoomTINI PayloadTINI ObliviousSenderSchedule
  constructor
  · intro h
    constructor
    · intro s₁ s₂
      exact ((observeWithSender_eq_iff allowed c (run s₁) (run s₂)).mp (h s₁ s₂)).2
    · intro s₁ s₂
      exact ((observeWithSender_eq_iff allowed c (run s₁) (run s₂)).mp (h s₁ s₂)).1
  · rintro ⟨hp, hs⟩ s₁ s₂
    exact (observeWithSender_eq_iff allowed c (run s₁) (run s₂)).mpr ⟨hs s₁ s₂, hp s₁ s₂⟩

/-- **Theorem T1.5 (General Necessary & Sufficient Characterization of Room TINI):**
    Under payload-only IFC (PayloadTINI) over arbitrary secret, principal, payload,
    and label spaces and arbitrary finite trace lengths, multi-principal room TINI
    with visible sender metadata holds IF AND ONLY IF the allowed-message sender
    schedule is secret-independent (oblivious). -/
theorem T1_general_tini_iff_oblivious_sender
    {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M)
    (hPayload : PayloadTINI allowed c run) :
    RoomTINI allowed c run ↔ ObliviousSenderSchedule allowed c run := by
  rw [T1_general_tini_iff_payload_and_oblivious]
  exact ⟨fun h => h.2, fun hs => ⟨hPayload, hs⟩⟩

/-! ### Multi-Owner Confidentiality Policy Instantiation -/

/-- Multi-owner provenance label: a message tagged with a list of owners is allowed
    at a recipient whose clearance set contains every owner in the label. -/
def multiOwnerAllowed {P : Type} [BEq P] (owners : List P) (clearance : List P) : Bool :=
  owners.all (fun o => clearance.contains o)

/-- Corollary for multi-owner confidentiality labels over arbitrary principal type P. -/
theorem T1_multi_owner_tini_iff_oblivious_sender
    {S P M : Type} [BEq P] (clearance : List P)
    (run : S → RoomTrace P (List P) M)
    (hPayload : PayloadTINI multiOwnerAllowed clearance run) :
    RoomTINI multiOwnerAllowed clearance run ↔
      ObliviousSenderSchedule multiOwnerAllowed clearance run :=
  T1_general_tini_iff_oblivious_sender multiOwnerAllowed clearance run hPayload

/-! ### General Composition, Prefix-Extension & High-Interleaving Invariance -/

theorem filterAllowed_append {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t₁ t₂ : RoomTrace P L M) :
    filterAllowed allowed c (t₁ ++ t₂) =
      filterAllowed allowed c t₁ ++ filterAllowed allowed c t₂ := by
  unfold filterAllowed
  exact List.filter_append t₁ t₂

theorem observeWithSender_append {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (t₁ t₂ : RoomTrace P L M) :
    observeWithSender allowed c (t₁ ++ t₂) =
      observeWithSender allowed c t₁ ++ observeWithSender allowed c t₂ := by
  unfold observeWithSender
  rw [filterAllowed_append, List.map_append]

/-- Sequential composition / prefix-extension of two TINI-preserving room segments
    preserves RoomTINI for arbitrary trace lengths. -/
theorem T1_prefix_extension_preserves_tini
    {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run₁ run₂ : S → RoomTrace P L M)
    (h₁ : RoomTINI allowed c run₁)
    (h₂ : RoomTINI allowed c run₂) :
    RoomTINI allowed c (fun s => run₁ s ++ run₂ s) := by
  intro s₁ s₂
  rw [observeWithSender_append, observeWithSender_append, h₁ s₁ s₂, h₂ s₁ s₂]

/-- Inserting a disallowed (high) step anywhere inside an arbitrary trace leaves
    sender-visible room observation completely invariant. -/
theorem T1_high_interleaving_invariant
    {P L M C : Type} (allowed : L → C → Bool) (c : C)
    (pre suf : RoomTrace P L M) (st : RoomStep P L M)
    (hHigh : allowed st.label c = false) :
    observeWithSender allowed c (pre ++ st :: suf) =
      observeWithSender allowed c (pre ++ suf) := by
  rw [observeWithSender_append, observeWithSender_append]
  congr 1
  unfold observeWithSender filterAllowed
  simp [hHigh]

/-- Appending a single high (disallowed) step preserves RoomTINI. -/
theorem T1_append_high_step_preserves_tini
    {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M) (step : S → RoomStep P L M)
    (hRun : RoomTINI allowed c run)
    (hHigh : ∀ s : S, allowed (step s).label c = false) :
    RoomTINI allowed c (fun s => run s ++ [step s]) := by
  apply T1_prefix_extension_preserves_tini allowed c run (fun s => [step s]) hRun
  intro s₁ s₂
  unfold observeWithSender filterAllowed
  simp [hHigh s₁, hHigh s₂]

/-- Appending a single low (allowed) step whose sender and payload are secret-independent
    preserves RoomTINI. -/
theorem T1_append_oblivious_low_step_preserves_tini
    {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M) (step : S → RoomStep P L M)
    (hRun : RoomTINI allowed c run)
    (hLow : ∀ s : S, allowed (step s).label c = true)
    (hSender : ∀ s₁ s₂ : S, (step s₁).sender = (step s₂).sender)
    (hPayload : ∀ s₁ s₂ : S, (step s₁).payload = (step s₂).payload) :
    RoomTINI allowed c (fun s => run s ++ [step s]) := by
  apply T1_prefix_extension_preserves_tini allowed c run (fun s => [step s]) hRun
  intro s₁ s₂
  unfold observeWithSender filterAllowed
  simp [hLow s₁, hLow s₂, hSender s₁ s₂, hPayload s₁ s₂]

/-- Build an n-turn trace from a turn-indexed step generator. -/
def runTurns {S P L M : Type} (stepAt : Nat → S → RoomStep P L M) :
    Nat → S → RoomTrace P L M
  | 0, _ => []
  | n + 1, s => runTurns stepAt n s ++ [stepAt n s]

/-- **Inductive n-Turn Preservation Theorem:**
    For any number of turns n : Nat, if every turn k < n is either uniformly high
    (disallowed for all secrets) or uniformly low with secret-independent sender
    and payload, then the n-turn room trace satisfies RoomTINI. -/
theorem T1_oblivious_scheduler_inductive_tini
    {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (stepAt : Nat → S → RoomStep P L M) :
    ∀ n : Nat,
      (∀ k : Nat, k < n →
        (∀ s : S, allowed (stepAt k s).label c = false) ∨
        ((∀ s : S, allowed (stepAt k s).label c = true) ∧
         (∀ s₁ s₂ : S, (stepAt k s₁).sender = (stepAt k s₂).sender) ∧
         (∀ s₁ s₂ : S, (stepAt k s₁).payload = (stepAt k s₂).payload))) →
      RoomTINI allowed c (runTurns stepAt n)
  | 0, _ => by
    intro s₁ s₂
    rfl
  | n + 1, h => by
    have hPrev : RoomTINI allowed c (runTurns stepAt n) :=
      T1_oblivious_scheduler_inductive_tini allowed c stepAt n
        (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    rcases h n (Nat.lt_succ_self n) with hHigh | ⟨hLow, hSend, hPay⟩
    · exact T1_append_high_step_preserves_tini allowed c (runTurns stepAt n) (stepAt n) hPrev hHigh
    · exact T1_append_oblivious_low_step_preserves_tini allowed c (runTurns stepAt n) (stepAt n)
        hPrev hLow hSend hPay

/-! ### General Counterexample Existence (Zero-Byte Secret Payload Leakage) -/

/-- Whenever two secret states s₁, s₂ induce distinct allowed senders at ANY index i,
    sender-visible RoomTINI fails — even if every payload is identical (0-byte secret
    payload). -/
theorem T1_general_counterexample_at_index
    {S P L M C : Type} (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M) (s₁ s₂ : S) (i : Nat)
    (hDiff : (observeSenders allowed c (run s₁))[i]? ≠ (observeSenders allowed c (run s₂))[i]?) :
    ¬ RoomTINI allowed c run := by
  intro hTini
  have hObs := hTini s₁ s₂
  have hSend : observeSenders allowed c (run s₁) = observeSenders allowed c (run s₂) :=
    ((observeWithSender_eq_iff allowed c (run s₁) (run s₂)).mp hObs).1
  exact hDiff (congrArg (fun xs => xs[i]?) hSend)

/-- **Zero-Byte Payload Constructive Counterexample:**
    For ANY distinct secrets s₁ ≠ s₂, ANY distinct principals p₁ ≠ p₂, ANY constant
    payload m₀ (0 bytes of secret in payload), and ANY allowed label l_pub, a
    secret-dependent sender choice breaks RoomTINI while satisfying PayloadTINI. -/
theorem T1_constant_payload_sender_leak
    {S P L M C : Type} [DecidableEq S]
    (allowed : L → C → Bool) (c : C)
    (s₁ s₂ : S) (hs : s₁ ≠ s₂)
    (p₁ p₂ : P) (hp : p₁ ≠ p₂)
    (l_pub : L) (hl : allowed l_pub c = true)
    (m₀ : M) :
    let run : S → RoomTrace P L M :=
      fun s => [⟨if s = s₁ then p₁ else p₂, l_pub, m₀⟩]
    PayloadTINI allowed c run ∧ ¬ RoomTINI allowed c run := by
  intro run
  constructor
  · intro a b
    unfold observePayload filterAllowed run
    simp [hl]
  · apply T1_general_counterexample_at_index allowed c run s₁ s₂ 0
    unfold observeSenders filterAllowed run
    have hneq : s₂ ≠ s₁ := fun h => hs h.symm
    simp [hl, hneq, hp]

/-! ### General Quantitative Posterior-Bound Preservation & Strict Leakage -/

/-- Total prior weight of a finite weighted prior over arbitrary secret space S. -/
def totalMass {S : Type} : List (S × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + totalMass rest

/-- Prior weight assigned to secret s* in prior μ. -/
def secretMass {S : Type} [DecidableEq S] (μ : List (S × Nat)) (sStar : S) : Nat :=
  totalMass (μ.filter (fun p => (if p.1 = sStar then true else false)))

/-- Total weight of the observation equivalence class { s | obs s = o }. -/
def obsClassMass {S O : Type} [DecidableEq O] (obs : S → O)
    (μ : List (S × Nat)) (o : O) : Nat :=
  totalMass (μ.filter (fun p => (if obs p.1 = o then true else false)))

/-- Joint weight of secret s* within observation class o. -/
def obsSecretMass {S O : Type} [DecidableEq S] [DecidableEq O] (obs : S → O)
    (μ : List (S × Nat)) (o : O) (sStar : S) : Nat :=
  totalMass (μ.filter (fun p => (if obs p.1 = o then true else false) && (if p.1 = sStar then true else false)))

private theorem filter_const_true {α : Type} (xs : List α) :
    xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem filter_const_false {α : Type} (xs : List α) :
    xs.filter (fun _ => false) = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

/-- **Quantitative Posterior Preservation under Oblivious Scheduling:**
    Whenever RoomTINI holds (equivalently, PayloadTINI + ObliviousSenderSchedule by
    Theorem T1.5), for EVERY finite prior μ over S, EVERY target secret s*, and
    EVERY observation o, the posterior equals the prior (zero Bayesian gain):
      obsSecretMass(o, s*) * totalMass(μ) = secretMass(s*) * obsClassMass(o). -/
theorem T1_oblivious_posterior_equals_prior
    {S P L M C : Type} [DecidableEq S] [DecidableEq P] [DecidableEq M]
    (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M)
    (hTini : RoomTINI allowed c run)
    (μ : List (S × Nat)) (o : List (P × M)) (sStar : S) :
    obsSecretMass (fun s => observeWithSender allowed c (run s)) μ o sStar * totalMass μ =
      secretMass μ sStar * obsClassMass (fun s => observeWithSender allowed c (run s)) μ o := by
  cases μ with
  | nil =>
    simp [obsSecretMass, obsClassMass, secretMass, totalMass]
  | cons hd tl =>
    let obs := fun s => observeWithSender allowed c (run s)
    have hconst : ∀ s : S, obs s = obs hd.1 := fun s => hTini s hd.1
    by_cases ho : obs hd.1 = o
    · have hAll : ∀ p : S × Nat, (if obs p.1 = o then true else false) = true := by
        intro p
        simp [hconst p.1, ho]
      have hClass : obsClassMass obs (hd :: tl) o = totalMass (hd :: tl) := by
        unfold obsClassMass
        have hEq : (hd :: tl).filter (fun p => (if obs p.1 = o then true else false)) =
                   (hd :: tl).filter (fun _ => true) :=
          List.filter_congr (fun p _ => hAll p)
        rw [hEq, filter_const_true]
      have hSec : obsSecretMass obs (hd :: tl) o sStar = secretMass (hd :: tl) sStar := by
        unfold obsSecretMass secretMass
        have hEq : (hd :: tl).filter (fun p => (if obs p.1 = o then true else false) && (if p.1 = sStar then true else false)) =
                   (hd :: tl).filter (fun p => (if p.1 = sStar then true else false)) :=
          List.filter_congr (fun p _ => by simp [hAll p])
        rw [hEq]
      rw [hClass, hSec]
    · have hNone : ∀ p : S × Nat, (if obs p.1 = o then true else false) = false := by
        intro p
        simp [hconst p.1, ho]
      have hClass : obsClassMass obs (hd :: tl) o = 0 := by
        unfold obsClassMass
        have hEq : (hd :: tl).filter (fun p => (if obs p.1 = o then true else false)) =
                   (hd :: tl).filter (fun _ => false) :=
          List.filter_congr (fun p _ => hNone p)
        rw [hEq, filter_const_false, totalMass]
      have hSec : obsSecretMass obs (hd :: tl) o sStar = 0 := by
        unfold obsSecretMass
        have hEq : (hd :: tl).filter (fun p => (if obs p.1 = o then true else false) && (if p.1 = sStar then true else false)) =
                   (hd :: tl).filter (fun _ => false) :=
          List.filter_congr (fun p _ => by simp [hNone p])
        rw [hEq, filter_const_false, totalMass]
      rw [hClass, hSec]
      simp

/-- **Strict Quantitative Leakage under Secret-Dependent Sender Choice:**
    Suppose two distinct secret states s₁ ≠ s₂ have positive prior weights w₁, w₂ > 0,
    produce identical allowed payloads, yet produce distinct allowed sender sequences.
    Then on the prior μ = [(s₁, w₁), (s₂, w₂)]:
      (1) Under payload-only observation, s₁ and s₂ remain pooled (posterior = prior,
          strictly < 1 since w₂ > 0).
      (2) Under sender-visible observation, s₁ and s₂ are strictly partitioned into
          singleton equivalence classes with posterior certainty = 1 (obsSecretMass = obsClassMass = w₁ > 0). -/
theorem T1_sender_leak_strict_partition
    {S P L M C : Type} [DecidableEq S] [DecidableEq P] [DecidableEq M]
    (allowed : L → C → Bool) (c : C)
    (run : S → RoomTrace P L M)
    (s₁ s₂ : S) (hs : s₁ ≠ s₂)
    (w₁ w₂ : Nat) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hSamePay : observePayload allowed c (run s₁) = observePayload allowed c (run s₂))
    (hDiffSend : observeSenders allowed c (run s₁) ≠ observeSenders allowed c (run s₂)) :
    let μ : List (S × Nat) := [(s₁, w₁), (s₂, w₂)]
    let oPay := observePayload allowed c (run s₁)
    let oFull₁ := observeWithSender allowed c (run s₁)
    -- (1) Payload-only observer pools s₁ and s₂: posterior < 1
    obsSecretMass (fun s => observePayload allowed c (run s)) μ oPay s₁ <
      obsClassMass (fun s => observePayload allowed c (run s)) μ oPay ∧
    -- (2) Sender-visible observer isolates s₁ with posterior certainty 1 (w₁ / w₁)
    obsSecretMass (fun s => observeWithSender allowed c (run s)) μ oFull₁ s₁ = w₁ ∧
    obsClassMass (fun s => observeWithSender allowed c (run s)) μ oFull₁ = w₁ ∧
    0 < obsClassMass (fun s => observeWithSender allowed c (run s)) μ oFull₁ := by
  intro μ oPay oFull₁
  have hDiffFull : observeWithSender allowed c (run s₂) ≠ observeWithSender allowed c (run s₁) := by
    intro hEq
    have hSendEq : observeSenders allowed c (run s₂) = observeSenders allowed c (run s₁) :=
      ((observeWithSender_eq_iff allowed c (run s₂) (run s₁)).mp hEq).1
    exact hDiffSend hSendEq.symm
  have hneq21 : s₂ ≠ s₁ := fun h => hs h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold obsSecretMass obsClassMass μ oPay
    simp [hSamePay, hneq21, totalMass]
    omega
  · unfold obsSecretMass μ oFull₁
    simp [hDiffFull, hneq21, totalMass]
  · unfold obsClassMass μ oFull₁
    simp [hDiffFull, totalMass]
  · unfold obsClassMass μ oFull₁
    simp [hDiffFull, totalMass]
    exact hw₁

end AC.GeneralTINI
