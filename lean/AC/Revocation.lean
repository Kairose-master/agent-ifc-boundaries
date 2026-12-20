/-
  AC.Revocation — Dynamic Coalition & Post-Hoc Revocation / Epoch Boundary Invariants
  (AC-3 / H-03 & H-12, Theorems T3.1 and T3.2).

  Proves:
  * T3.1 (Post-Hoc Revocation & Stale-Clearance Residual Leakage Counterexample):
    Under staleSnapshotAllow (which checks credentials against cached clearance from
    issuedEpoch without verifying current-epoch revocation or clearance drops), when a
    principal's clearance drops from Secret to Public at epoch e_rev = 2 during a
    partitioned/asynchronous delivery window, a stale credential combines with a
    pre-revocation transcript and a fresh post-revocation disclosure to leak a secret
    bit to a now-Public observer.
  * T3.2 (Epoch-Bounded Monotone Revocation & Ledger Horizon Invariant):
    Under epochMonotoneAllow:
    1. revoked_stays_denied: any credential revoked at r ≤ e is rejected at every e' ≥ r.
    2. clearance_drop_monotone: when clearance drops c(e₁) ≥ c(e₂), no post-revocation
       event at e₂ exceeding c(e₂) is admitted, and any stale credential whose granted
       level exceeds c(e₂) is rejected outright.
    3. T3_2_epoch_horizon_TINI & T3_2_posterior_bound: combining a pre-revocation
       public-safe transcript with epoch-bounded post-revocation deliveries preserves
       termination-insensitive noninterference (TINI) and the exact finite posterior bound.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/
import AC.Lattice
import AC.Ref
import AC.PosteriorBound

namespace AC.Revocation

open AC.Level
open AC.PosteriorBound

/-- Monotonically increasing permission epoch counter. -/
abbrev Epoch := Nat

/-- Per-epoch clearance schedule mapping each epoch to a principal's active clearance. -/
abbrev ClearanceSchedule := Epoch → Level

/-- Epoch-scoped capability credential issued to a principal. -/
structure Credential where
  principalId : Nat
  issuedEpoch : Epoch
  revokedAt : Option Epoch
  grantedLevel : Level
  deriving DecidableEq, Repr

/-- A disclosure event arriving at a specific epoch with a confidentiality label and observable tag. -/
structure DisclosureEvent where
  epoch : Epoch
  payloadLabel : Level
  payloadTag : Nat
  deriving DecidableEq, Repr

/-- True iff the credential was revoked at or before epoch e. -/
def isRevokedAt (cred : Credential) (e : Epoch) : Bool :=
  match cred.revokedAt with
  | none => false
  | some r => decide (r ≤ e)

/-- Policy 1 (Vulnerable): checks payload against cached/stale clearance from issuedEpoch
    without checking current-epoch revocation or cross-epoch clearance drops. -/
def staleSnapshotAllow (sched : ClearanceSchedule) (cred : Credential) (ev : DisclosureEvent) : Bool :=
  allow ev.payloadLabel (sched cred.issuedEpoch) && allow ev.payloadLabel cred.grantedLevel

/-- Policy 2 (Hardened): enforces current epoch binding, revocation permanence,
    current-epoch clearance, and cross-epoch horizon monotonicity when clearance drops. -/
def epochMonotoneAllow (sched : ClearanceSchedule) (currentEpoch : Epoch)
    (cred : Credential) (ev : DisclosureEvent) : Bool :=
  decide (ev.epoch = currentEpoch)
    && decide (cred.issuedEpoch ≤ currentEpoch)
    && !(isRevokedAt cred currentEpoch)
    && leq cred.grantedLevel (sched currentEpoch)
    && allow ev.payloadLabel (sched currentEpoch)
    && allow ev.payloadLabel cred.grantedLevel

/-- Combined observer view: pre-revocation transcript plus delivered post-revocation payload tags. -/
def observeDelivery (pol : DisclosureEvent → Bool) (preTranscript : List Nat)
    (ev : DisclosureEvent) : List Nat :=
  if pol ev then preTranscript ++ [ev.payloadTag] else preTranscript

/-- Epoch-filtered trace over a list of post-revocation events appended to a pre-revocation transcript. -/
def epochTrace (sched : ClearanceSchedule) (cred : Credential)
    (preTranscript : List Nat) (evs : List DisclosureEvent) : List Nat :=
  preTranscript ++ (evs.filter (fun ev => epochMonotoneAllow sched ev.epoch cred ev)).map DisclosureEvent.payloadTag

-- ===========================================================================
-- Theorem T3.1: Post-Hoc Revocation & Stale-Clearance Residual Leakage
-- ===========================================================================

/-- Clearance drops from Secret (epoch < 2) to Public (epoch ≥ 2). -/
def revocationSchedule : ClearanceSchedule :=
  fun e => if e < 2 then Level.secret else Level.pub

/-- Stale credential issued at epoch 1 (Secret), revoked at epoch 2. -/
def staleCred : Credential :=
  { principalId := 1, issuedEpoch := 1, revokedAt := some 2, grantedLevel := Level.secret }

/-- Pre-revocation public-safe transcript cached before epoch 2. -/
def cachedTranscript : List Nat := [0]

/-- Post-revocation disclosure carrying secret bit = 0 at epoch 2. -/
def postRevEvent0 : DisclosureEvent :=
  { epoch := 2, payloadLabel := Level.secret, payloadTag := 0 }

/-- Post-revocation disclosure carrying secret bit = 1 at epoch 2. -/
def postRevEvent1 : DisclosureEvent :=
  { epoch := 2, payloadLabel := Level.secret, payloadTag := 1 }

/-- **Theorem T3.1 (Constructive Residual Leakage Counterexample):**
    When clearance drops Secret → Public at epoch 2 during partitioned delivery:
    (1) staleSnapshotAllow admits both secret-differing post-revocation disclosures,
    (2) combining the cached transcript with the admitted disclosure distinguishes the secret bit,
    (3) epochMonotoneAllow denies both disclosures, restoring indistinguishability. -/
theorem T3_1 :
    revocationSchedule 1 = Level.secret
    ∧ revocationSchedule 2 = Level.pub
    ∧ staleSnapshotAllow revocationSchedule staleCred postRevEvent0 = true
    ∧ staleSnapshotAllow revocationSchedule staleCred postRevEvent1 = true
    ∧ observeDelivery (staleSnapshotAllow revocationSchedule staleCred) cachedTranscript postRevEvent0
        ≠ observeDelivery (staleSnapshotAllow revocationSchedule staleCred) cachedTranscript postRevEvent1
    ∧ epochMonotoneAllow revocationSchedule 2 staleCred postRevEvent0 = false
    ∧ epochMonotoneAllow revocationSchedule 2 staleCred postRevEvent1 = false
    ∧ observeDelivery (epochMonotoneAllow revocationSchedule 2 staleCred) cachedTranscript postRevEvent0
        = observeDelivery (epochMonotoneAllow revocationSchedule 2 staleCred) cachedTranscript postRevEvent1 := by
  decide

-- ===========================================================================
-- Theorem T3.2: Epoch-Bounded Monotone Revocation & Ledger Horizon Invariant
-- ===========================================================================

/-- Revocation flag is monotone in epoch: once revoked at r, isRevokedAt stays true for all e ≥ r. -/
theorem isRevokedAt_monotone {cred : Credential} {r e : Epoch}
    (hrev : cred.revokedAt = some r) (hle : r ≤ e) :
    isRevokedAt cred e = true := by
  simp [isRevokedAt, hrev, hle]

/-- **T3.2 (Part 1) — Revocation Permanence:**
    Any credential revoked at epoch r is rejected by epochMonotoneAllow at every epoch e ≥ r. -/
theorem revoked_stays_denied (sched : ClearanceSchedule) (cred : Credential)
    (ev : DisclosureEvent) {r e : Epoch}
    (hrev : cred.revokedAt = some r) (hle : r ≤ e) :
    epochMonotoneAllow sched e cred ev = false := by
  have hr : isRevokedAt cred e = true := isRevokedAt_monotone hrev hle
  simp [epochMonotoneAllow, hr]

/-- Corollary: revocation permanence extends transitively across any subsequent epoch e₂ ≥ e₁ ≥ r. -/
theorem revoked_stays_denied_future (sched : ClearanceSchedule) (cred : Credential)
    (ev : DisclosureEvent) {r e₁ e₂ : Epoch}
    (hrev : cred.revokedAt = some r) (h1 : r ≤ e₁) (h2 : e₁ ≤ e₂) :
    epochMonotoneAllow sched e₂ cred ev = false :=
  revoked_stays_denied sched cred ev hrev (Nat.le_trans h1 h2)

/-- **T3.2 (Part 2a) — Clearance-Drop Monotonicity on Events:**
    When clearance drops c(e₁) ≥ c(e₂), no post-revocation event at e₂ whose payload
    label exceeds c(e₂) is admitted by epochMonotoneAllow. -/
theorem clearance_drop_monotone (sched : ClearanceSchedule) (cred : Credential)
    (ev : DisclosureEvent) {e₁ e₂ : Epoch}
    (_hdrop : leq (sched e₂) (sched e₁) = true)
    (hexceeds : allow ev.payloadLabel (sched e₂) = false) :
    epochMonotoneAllow sched e₂ cred ev = false := by
  simp [epochMonotoneAllow, hexceeds]

/-- **T3.2 (Part 2b) — Stale-Credential Rejection on Clearance Drop:**
    Whenever a credential's grantedLevel exceeds the current epoch clearance c(e₂),
    epochMonotoneAllow rejects it regardless of the event's payload label. -/
theorem stale_credential_after_drop_denied (sched : ClearanceSchedule) (cred : Credential)
    (ev : DisclosureEvent) {e₂ : Epoch}
    (hstale : leq cred.grantedLevel (sched e₂) = false) :
    epochMonotoneAllow sched e₂ cred ev = false := by
  simp [epochMonotoneAllow, hstale]

/-- **T3.2 (Part 2c) — Epoch-Binding Soundness:**
    An event whose epoch differs from the current epoch, or arrives before credential issuance,
    is always rejected. -/
theorem epoch_mismatch_denied (sched : ClearanceSchedule) (cred : Credential)
    (ev : DisclosureEvent) {e : Epoch}
    (hne : ev.epoch ≠ e) :
    epochMonotoneAllow sched e cred ev = false := by
  simp [epochMonotoneAllow, hne]

/-- Soundness of admission: if epochMonotoneAllow admits an event, then the event is epoch-matched,
    the credential is not revoked, its grantedLevel ≤ c(e), and the payload flows to c(e). -/
theorem epochMonotoneAllow_sound {sched : ClearanceSchedule} {e : Epoch}
    {cred : Credential} {ev : DisclosureEvent}
    (h : epochMonotoneAllow sched e cred ev = true) :
    ev.epoch = e
    ∧ cred.issuedEpoch ≤ e
    ∧ isRevokedAt cred e = false
    ∧ leq cred.grantedLevel (sched e) = true
    ∧ allow ev.payloadLabel (sched e) = true
    ∧ allow ev.payloadLabel cred.grantedLevel = true := by
  simp only [epochMonotoneAllow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Under a non-increasing (antitone) clearance schedule, any event admitted at e₂ ≥ e₁
    also flows to the earlier clearance c(e₁). -/
theorem admitted_flows_to_prior_clearance {sched : ClearanceSchedule}
    (hantitone : ∀ e₁ e₂, e₁ ≤ e₂ → leq (sched e₂) (sched e₁) = true)
    {e₁ e₂ : Epoch} (hle : e₁ ≤ e₂) {cred : Credential} {ev : DisclosureEvent}
    (hadmit : epochMonotoneAllow sched e₂ cred ev = true) :
    allow ev.payloadLabel (sched e₁) = true := by
  have hs := epochMonotoneAllow_sound hadmit
  exact leq_trans hs.2.2.2.2.1 (hantitone e₁ e₂ hle)

/-- Helper: if every event in a list is denied by epochMonotoneAllow, the filtered trace is empty. -/
theorem filter_all_denied_nil (sched : ClearanceSchedule) (cred : Credential)
    (evs : List DisclosureEvent)
    (hdeny : ∀ ev ∈ evs, epochMonotoneAllow sched ev.epoch cred ev = false) :
    evs.filter (fun ev => epochMonotoneAllow sched ev.epoch cred ev) = [] := by
  induction evs with
  | nil => rfl
  | cons x xs ih =>
    have hx : epochMonotoneAllow sched x.epoch cred x = false :=
      hdeny x (List.mem_cons_self ..)
    simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun ev hev => hdeny ev (List.mem_cons_of_mem x hev))

/-- **T3.2 (Part 3a) — Post-Revocation Trace Collapse:**
    If a credential was revoked at r and all post-revocation events occur at epochs ≥ r,
    then epochTrace leaves the pre-revocation transcript completely unchanged. -/
theorem post_revocation_trace_eq_pre (sched : ClearanceSchedule) (cred : Credential)
    (pre : List Nat) (evs : List DisclosureEvent) {r : Epoch}
    (hrev : cred.revokedAt = some r)
    (hpost : ∀ ev ∈ evs, r ≤ ev.epoch) :
    epochTrace sched cred pre evs = pre := by
  unfold epochTrace
  have hnil := filter_all_denied_nil sched cred evs (fun ev hev =>
    revoked_stays_denied sched cred ev hrev (hpost ev hev))
  simp [hnil]

/-- **T3.2 (Part 3b) — Epoch-Horizon TINI:**
    Combining a secret-independent pre-revocation transcript with two secret-differing
    post-revocation event streams (where every event either arrives at epoch ≥ r for a
    revoked credential, or exceeds the active epoch clearance) yields identical traces. -/
theorem T3_2_epoch_horizon_TINI (sched : ClearanceSchedule) (cred : Credential)
    (pre : List Nat) (evs₁ evs₂ : List DisclosureEvent)
    (h1 : ∀ ev ∈ evs₁, epochMonotoneAllow sched ev.epoch cred ev = false)
    (h2 : ∀ ev ∈ evs₂, epochMonotoneAllow sched ev.epoch cred ev = false) :
    epochTrace sched cred pre evs₁ = epochTrace sched cred pre evs₂ := by
  unfold epochTrace
  rw [filter_all_denied_nil sched cred evs₁ h1, filter_all_denied_nil sched cred evs₂ h2]

/-- Helper: filtering by a constant observation equal to c keeps every element. -/
private theorem filter_const_obs_eq {W O : Type} [DecidableEq O]
    {obs : W → O} {c : O} (hconst : ∀ w, obs w = c) (ws : List (W × Nat)) :
    ws.filter (fun p => decide (obs p.1 = c)) = ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, hconst x.1, decide_true, ↓reduceIte, ih]

/-- Helper: filtering by (obs = c && sec == s) reduces to (sec == s) when obs is constant c. -/
private theorem filter_const_obs_sec_eq {W O : Type} [DecidableEq O]
    {obs : W → O} {c : O} (sec : W → Bool) (s : Bool)
    (hconst : ∀ w, obs w = c) (ws : List (W × Nat)) :
    ws.filter (fun p => decide (obs p.1 = c) && (sec p.1 == s)) =
    ws.filter (fun p => sec p.1 == s) := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, hconst x.1, decide_true, Bool.true_and, ih]

/-- Helper: filtering by (obs = o && sec == s) is empty when obs is constant c ≠ o. -/
private theorem filter_const_obs_sec_ne {W O : Type} [DecidableEq O]
    {obs : W → O} {c o : O} (sec : W → Bool) (s : Bool)
    (hconst : ∀ w, obs w = c) (hne : o ≠ c) (ws : List (W × Nat)) :
    ws.filter (fun p => decide (obs p.1 = o) && (sec p.1 == s)) = [] := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have hneq : obs x.1 ≠ o := by rw [hconst x.1]; exact Ne.symm hne
    simp only [List.filter_cons, decide_eq_false hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]

/-- Helper: when an observation function is constant across all worlds in ws,
    any prior secret bound is preserved as a PosteriorBound. -/
theorem const_obs_preserves_posteriorBound {W O : Type} [DecidableEq O]
    {obs : W → O} {c : O} {sec : W → Bool} {ws : List (W × Nat)} {num den : Nat}
    (hconst : ∀ w, obs w = c)
    (hprior : ∀ s, priorSecretMass sec ws s * den ≤ num * mass ws) :
    PosteriorBound obs sec ws num den := by
  intro o s
  by_cases ho : o = c
  · rw [ho]
    unfold classMass classSecretMass
    rw [filter_const_obs_eq hconst ws, filter_const_obs_sec_eq sec s hconst ws]
    exact hprior s
  · unfold classSecretMass
    rw [filter_const_obs_sec_ne sec s hconst ho ws]
    simp [mass]

/-- **T3.2 (Part 3c) — Epoch-Horizon Finite Posterior Bound:**
    For any finite weighted world table ws satisfying prior bound num/den, if a credential
    is revoked at epoch r and every world's post-revocation events occur at epochs ≥ r,
    then the combined observer view (pre-revocation public transcript + epoch-bounded
    post-revocation trace) preserves PosteriorBound num/den with zero information gain. -/
theorem T3_2_posterior_bound {W : Type}
    (sched : ClearanceSchedule) (cred : Credential) (pre : List Nat)
    (postEvents : W → List DisclosureEvent) (sec : W → Bool)
    (ws : List (W × Nat)) {r : Epoch} {num den : Nat}
    (hrev : cred.revokedAt = some r)
    (hpost : ∀ w, ∀ ev ∈ postEvents w, r ≤ ev.epoch)
    (hprior : ∀ s, priorSecretMass sec ws s * den ≤ num * mass ws) :
    PosteriorBound (fun w => epochTrace sched cred pre (postEvents w)) sec ws num den := by
  apply const_obs_preserves_posteriorBound (c := pre)
  · intro w
    exact post_revocation_trace_eq_pre sched cred pre (postEvents w) hrev (hpost w)
  · exact hprior

end AC.Revocation
