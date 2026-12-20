/-
  AC.Approval — Approval-Latency, Rejection/Expiry Oracles & Composable Declassification
  Quorum Invariants (AC-4 / H-04, H-05, H-14, H-15, H-16, Theorems T4.1 and T4.2).

  Proves:
  * T4.1 (Approval-Latency, Rejection/Expiry & Partial-Quorum Oracle Counterexamples):
    1. T4_1_expiry_oracle_leak: even when payloads are Public and identical, if approval
       latency or Rejected/Expired non-delivery correlates with the secret world, a joint
       observer distinguishes the secret worlds under naiveApprovalDelivery.
    2. T4_1_partial_quorum_leak: under naivePartialQuorumAllow (or duplicate-approver
       padding / stale-epoch / cross-scope replay), an unauthorized declassification
       leaks a Secret payload to a Public observer, whereas decoupledQuorumAllow denies it.
  * T4.2 (Decoupled Constant-Slot Quorum Declassification Invariant):
    Under decoupledQuorumAllow & decoupledSlotEmit:
    1. quorum_soundness & duplicate_approver_rejected: any partial quorum
       (distinct approvers < requiredQuorum), zero-quorum, or duplicate-approver spoof
       is strictly denied.
    2. epoch_scope_binding & non_approved_denied: any wrong-epoch grant, wrong-scope
       grant, or non-Approved outcome (Rejected/Expired/Pending) is strictly denied.
    3. T4_2_decoupled_slot_TINI & T4_2_posterior_bound: under decoupled constant-slot
       emission (fixed slotCadence emitting identical placeholderTag independent of
       Rejected/Expired/Pending or variable latencySlots), observers' traces are
       indistinguishable across secret worlds and preserve the exact finite posterior bound.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/
import AC.Lattice
import AC.Ref
import AC.PosteriorBound
import AC.Revocation

namespace AC.Approval

open AC.Level
open AC.PosteriorBound
open AC.Revocation

/-- Outcome of an asynchronous owner/quorum approval workflow. -/
inductive ApprovalOutcome where
  | Approved
  | Rejected
  | Expired
  | Pending
  deriving DecidableEq, Repr

/-- Composable multi-approver declassification grant bound to a permission epoch and scope hash. -/
structure QuorumGrant where
  approvers : List Nat
  requiredQuorum : Nat
  targetEpoch : Nat
  scopeHash : Nat
  deriving DecidableEq, Repr

/-- Constant-slot delivery cadence for decoupling approval latency/outcome from observer rooms. -/
structure SlotSchedule where
  slotCadence : Nat
  placeholderTag : Nat
  deriving DecidableEq, Repr

/-- An approval-gated delivery request evaluated by the reference monitor. -/
structure ApprovalRequest where
  outcome : ApprovalOutcome
  latencySlots : Nat
  currentEpoch : Nat
  payloadScopeHash : Nat
  payloadLabel : Level
  recipientClearance : Level
  payloadTag : Nat
  grant : QuorumGrant
  deriving DecidableEq, Repr

/-- Pure deduplication of approver IDs preserving order of last occurrence. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if x ∈ rest then rest else x :: rest

/-- Count of distinct approver IDs in a quorum grant. -/
def distinctApproverCount (xs : List Nat) : Nat :=
  (dedupNat xs).length

/-- Policy 1a (Vulnerable): emits approval outcome and variable latency directly into the observer room. -/
def naiveApprovalObserve (req : ApprovalRequest) : ApprovalOutcome × Nat :=
  (req.outcome, req.latencySlots)

/-- Policy 1b (Vulnerable): accepts any non-empty approver list without checking quorum threshold,
    distinctness, epoch binding, or scope binding. -/
def naivePartialQuorumAllow (req : ApprovalRequest) : Bool :=
  decide (req.grant.approvers.length ≥ 1)

/-- Policy 2 (Hardened): enforces Approved outcome, requiredQuorum ≥ 1, distinct approvers ≥ requiredQuorum,
    exact currentEpoch binding, and exact payloadScopeHash binding. -/
def decoupledQuorumAllow (req : ApprovalRequest) : Bool :=
  decide (req.outcome = ApprovalOutcome.Approved)
    && decide (req.grant.requiredQuorum ≥ 1)
    && decide (distinctApproverCount req.grant.approvers ≥ req.grant.requiredQuorum)
    && decide (req.grant.targetEpoch = req.currentEpoch)
    && decide (req.grant.scopeHash = req.payloadScopeHash)

/-- Constant-slot emission: always emits at fixed slotCadence, replacing any denied/unapproved
    delivery (Rejected, Expired, Pending, or invalid quorum) with identical placeholderTag. -/
def decoupledSlotEmit (sched : SlotSchedule) (req : ApprovalRequest) : Nat × Nat :=
  if decoupledQuorumAllow req then
    (sched.slotCadence, req.payloadTag)
  else
    (sched.slotCadence, sched.placeholderTag)

/-- Trace of constant-slot emissions over a sequence of approval requests. -/
def decoupledSlotTrace (sched : SlotSchedule) (reqs : List ApprovalRequest) : List (Nat × Nat) :=
  reqs.map (decoupledSlotEmit sched)

/-! ### Helper lemmas for deduplication -/

theorem dedupNat_length_le (xs : List Nat) : (dedupNat xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [dedupNat]
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ ih

theorem mem_dedupNat_iff (a : Nat) (xs : List Nat) : a ∈ dedupNat xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [dedupNat]
    split
    · rename_i hmem
      constructor
      · intro h; exact List.mem_cons_of_mem x (ih.mp h)
      · intro h
        cases List.mem_cons.mp h with
        | inl heq => rw [heq]; exact hmem
        | inr htail => exact ih.mpr htail
    · rename_i hnmem
      simp [List.mem_cons, ih]

theorem dedupNat_replicate_le_one (n : Nat) (a : Nat) :
    (dedupNat (List.replicate n a)).length ≤ 1 := by
  induction n with
  | zero => simp [dedupNat]
  | succ k ih =>
    simp only [List.replicate_succ, dedupNat]
    split
    · exact ih
    · rename_i hnmem
      have hk : dedupNat (List.replicate k a) = [] := by
        cases hlist : dedupNat (List.replicate k a) with
        | nil => rfl
        | cons y ys =>
          exfalso
          have hy : y ∈ dedupNat (List.replicate k a) := by simp [hlist]
          have hrep : y ∈ List.replicate k a := (mem_dedupNat_iff y _).mp hy
          have hya : y = a := List.eq_of_mem_replicate hrep
          rw [hya] at hy
          exact hnmem hy
      simp [hk]

/-! ### T4.1 — Approval-Latency, Rejection/Expiry & Partial-Quorum Oracle Counterexamples -/

/-- Witness request for T4.1a: both worlds carry identical Public payloads,
    but world false expires at latency 10 while world true rejects at latency 2. -/
def expiryOracleReq (secretBit : Bool) : ApprovalRequest :=
  { outcome := if secretBit then ApprovalOutcome.Rejected else ApprovalOutcome.Expired
    latencySlots := if secretBit then 2 else 10
    currentEpoch := 1
    payloadScopeHash := 42
    payloadLabel := pub
    recipientClearance := pub
    payloadTag := 0
    grant := { approvers := [], requiredQuorum := 2, targetEpoch := 1, scopeHash := 42 } }

/-- **T4.1 (Part 1) — Approval-Latency & Rejection/Expiry Oracle Counterexample:**
    Even though both worlds carry identical Public payloads (payloadLabel = pub,
    payloadTag = 0), naiveApprovalObserve exposes (outcome, latencySlots) and
    distinguishes the secret worlds. -/
theorem T4_1_expiry_oracle_leak :
    (expiryOracleReq false).payloadLabel = pub
    ∧ (expiryOracleReq true).payloadLabel = pub
    ∧ (expiryOracleReq false).payloadTag = (expiryOracleReq true).payloadTag
    ∧ naiveApprovalObserve (expiryOracleReq false) ≠ naiveApprovalObserve (expiryOracleReq true) := by
  decide

/-- Witness request for T4.1b: a Secret payload targeting a Public observer with only
    1 approver (partial quorum) or duplicated approver [1, 1] when requiredQuorum = 2. -/
def partialQuorumReq : ApprovalRequest :=
  { outcome := ApprovalOutcome.Approved
    latencySlots := 1
    currentEpoch := 3
    payloadScopeHash := 77
    payloadLabel := secret
    recipientClearance := pub
    payloadTag := 999
    grant := { approvers := [1, 1], requiredQuorum := 2, targetEpoch := 3, scopeHash := 77 } }

/-- Witness request for T4.1c: cross-scope replay where a valid 2-of-2 quorum for scope 10
    is replayed against scope 77. -/
def crossScopeReplayReq : ApprovalRequest :=
  { outcome := ApprovalOutcome.Approved
    latencySlots := 1
    currentEpoch := 3
    payloadScopeHash := 77
    payloadLabel := secret
    recipientClearance := pub
    payloadTag := 888
    grant := { approvers := [1, 2], requiredQuorum := 2, targetEpoch := 3, scopeHash := 10 } }

/-- **T4.1 (Part 2) — Partial-Quorum, Duplicate-Approver & Cross-Scope Replay Counterexample:**
    naivePartialQuorumAllow admits both duplicate-approver partial-quorum and cross-scope
    replay of a Secret payload to a Public observer, whereas decoupledQuorumAllow strictly
    denies both. -/
theorem T4_1_partial_quorum_leak :
    naivePartialQuorumAllow partialQuorumReq = true
    ∧ decoupledQuorumAllow partialQuorumReq = false
    ∧ naivePartialQuorumAllow crossScopeReplayReq = true
    ∧ decoupledQuorumAllow crossScopeReplayReq = false := by
  decide

/-- Witness 2-world uniform table showing that naiveApprovalObserve breaches the 1/2
    posterior bound on expiryOracleReq. -/
theorem T4_1_expiry_oracle_breaches_posterior :
    ¬ PosteriorBound (fun b : Bool => naiveApprovalObserve (expiryOracleReq b))
        id [(false, 1), (true, 1)] 1 2 := by
  intro h
  have hspec := h (ApprovalOutcome.Rejected, 2) true
  revert hspec
  decide

/-! ### T4.2 — Decoupled Constant-Slot Quorum Declassification Invariant -/

/-- **T4.2 (Part 1a) — Quorum Soundness:**
    If distinct approvers are strictly below requiredQuorum, decoupledQuorumAllow denies. -/
theorem quorum_soundness (req : ApprovalRequest)
    (hlt : distinctApproverCount req.grant.approvers < req.grant.requiredQuorum) :
    decoupledQuorumAllow req = false := by
  have hge : ¬ (distinctApproverCount req.grant.approvers ≥ req.grant.requiredQuorum) :=
    Nat.not_le.mpr hlt
  simp [decoupledQuorumAllow, hge]

/-- **T4.2 (Part 1b) — Zero-Quorum Denied:**
    A degenerate grant with requiredQuorum = 0 is strictly denied. -/
theorem zero_quorum_denied (req : ApprovalRequest) (hz : req.grant.requiredQuorum = 0) :
    decoupledQuorumAllow req = false := by
  simp [decoupledQuorumAllow, hz]

/-- **T4.2 (Part 1c) — Duplicate-Approver Spoofing Resistance:**
    Padding a grant with any number n of copies of a single approver ID a can never
    satisfy requiredQuorum ≥ 2. -/
theorem duplicate_approver_rejected (req : ApprovalRequest) (n a : Nat)
    (hdup : req.grant.approvers = List.replicate n a)
    (hreq : req.grant.requiredQuorum ≥ 2) :
    decoupledQuorumAllow req = false := by
  apply quorum_soundness
  unfold distinctApproverCount
  rw [hdup]
  have hle := dedupNat_replicate_le_one n a
  omega

/-- **T4.2 (Part 2a) — Epoch & Scope Binding:**
    Any wrong-epoch grant or wrong-scope grant is strictly denied. -/
theorem epoch_scope_binding (req : ApprovalRequest)
    (hbad : req.grant.targetEpoch ≠ req.currentEpoch ∨ req.grant.scopeHash ≠ req.payloadScopeHash) :
    decoupledQuorumAllow req = false := by
  cases hbad with
  | inl he => simp [decoupledQuorumAllow, he]
  | inr hs => simp [decoupledQuorumAllow, hs]

/-- **T4.2 (Part 2b) — Non-Approved Outcomes Denied:**
    Rejected, Expired, and Pending outcomes are always denied. -/
theorem non_approved_denied (req : ApprovalRequest)
    (hne : req.outcome ≠ ApprovalOutcome.Approved) :
    decoupledQuorumAllow req = false := by
  simp [decoupledQuorumAllow, hne]

/-- Soundness of admission: every admitted request satisfies Approved outcome,
    requiredQuorum ≥ 1, distinct approvers ≥ requiredQuorum, exact epoch match,
    and exact scope hash match. -/
theorem decoupledQuorumAllow_sound {req : ApprovalRequest}
    (h : decoupledQuorumAllow req = true) :
    req.outcome = ApprovalOutcome.Approved
    ∧ req.grant.requiredQuorum ≥ 1
    ∧ distinctApproverCount req.grant.approvers ≥ req.grant.requiredQuorum
    ∧ req.grant.targetEpoch = req.currentEpoch
    ∧ req.grant.scopeHash = req.payloadScopeHash := by
  simp only [decoupledQuorumAllow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- When decoupledQuorumAllow denies a request, decoupledSlotEmit outputs the constant
    (slotCadence, placeholderTag) independent of outcome or latencySlots. -/
theorem denied_emits_constant_slot (sched : SlotSchedule) (req : ApprovalRequest)
    (hdeny : decoupledQuorumAllow req = false) :
    decoupledSlotEmit sched req = (sched.slotCadence, sched.placeholderTag) := by
  simp [decoupledSlotEmit, hdeny]

/-- Helper: if every request in a list is denied, decoupledSlotTrace collapses to a
    constant-length replicate of (slotCadence, placeholderTag). -/
theorem denied_trace_eq_replicate (sched : SlotSchedule) (reqs : List ApprovalRequest)
    (hdeny : ∀ r ∈ reqs, decoupledQuorumAllow r = false) :
    decoupledSlotTrace sched reqs =
      List.replicate reqs.length (sched.slotCadence, sched.placeholderTag) := by
  induction reqs with
  | nil => rfl
  | cons r rs ih =>
    have hr : decoupledQuorumAllow r = false := hdeny r (List.mem_cons_self ..)
    simp only [decoupledSlotTrace, List.map_cons, denied_emits_constant_slot sched r hr,
      List.length_cons, List.replicate_succ]
    congr 1
    exact ih (fun x hx => hdeny x (List.mem_cons_of_mem r hx))

/-- **T4.2 (Part 3a) — Decoupled Constant-Slot TINI:**
    Under decoupledSlotEmit, two secret-differing approval request streams of equal length
    whose requests are unapproved/unqualified (e.g., Rejected, Expired, Pending, or
    insufficient quorum with arbitrary variable latencySlots) produce identical observer traces. -/
theorem T4_2_decoupled_slot_TINI (sched : SlotSchedule)
    (rs₁ rs₂ : List ApprovalRequest)
    (hlen : rs₁.length = rs₂.length)
    (h1 : ∀ r ∈ rs₁, decoupledQuorumAllow r = false)
    (h2 : ∀ r ∈ rs₂, decoupledQuorumAllow r = false) :
    decoupledSlotTrace sched rs₁ = decoupledSlotTrace sched rs₂ := by
  rw [denied_trace_eq_replicate sched rs₁ h1, denied_trace_eq_replicate sched rs₂ h2, hlen]

/-- **T4.2 (Part 3b) — Decoupled Constant-Slot Finite Posterior Bound:**
    For any finite weighted world table ws satisfying prior bound num/den, if every world
    generates a fixed-length n stream of unapproved/unqualified approval attempts (varying
    arbitrarily in Rejected/Expired/Pending outcomes and latencySlots), then the decoupled
    constant-slot observer trace preserves PosteriorBound num/den with zero information gain. -/
theorem T4_2_posterior_bound {W : Type}
    (sched : SlotSchedule) (n : Nat)
    (streams : W → List ApprovalRequest) (sec : W → Bool)
    (ws : List (W × Nat)) {num den : Nat}
    (hlen : ∀ w, (streams w).length = n)
    (hdeny : ∀ w, ∀ r ∈ streams w, decoupledQuorumAllow r = false)
    (hprior : ∀ s, priorSecretMass sec ws s * den ≤ num * mass ws) :
    PosteriorBound (fun w => decoupledSlotTrace sched (streams w)) sec ws num den := by
  apply const_obs_preserves_posteriorBound
    (c := List.replicate n (sched.slotCadence, sched.placeholderTag))
  · intro w
    rw [denied_trace_eq_replicate sched (streams w) (hdeny w), hlen w]
  · exact hprior

end AC.Approval
