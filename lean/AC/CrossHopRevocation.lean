/-
  AC.CrossHopRevocation — Cross-Hop Revocation Race & Stale-Provenance Epoch Invalidation (H-13).

  Composes AC-2 (Multi-Hop Summarization), AC-3 (Epoch Revocation), and AC-5 (Cross-Principal Composition).

  Theorems:
    T7.1 — Stale-Epoch Multi-Hop Leak Witness (single-principal & cross-principal partial revocation)
    T7.2 — Epoch-Bound Provenance Soundness under Mid-Flight Revocation (fail-closed, re-eval, noninterference)
    T7.3 — Compositional Epoch-Monotonicity across Cross-Principal Digests (merge iff, async monotonicity,
           zero-lock locality for unaffected principals, n-hop chain soundness)

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.Lattice

namespace AC.CrossHopRevocation

open AC

/-- Principal identifier. -/
abbrev Principal := Nat

/-- Monotonically increasing per-principal policy/clearance epoch. -/
abbrev Epoch := Nat

/-- An immutable provenance entry attached to an in-flight multi-hop digest.
    Binding `(principal, label, sourceEpoch)` is the minimal tag required to detect
    mid-flight policy tightening without global synchronous locking. -/
structure ProvEntry where
  principal   : Principal
  label       : Level
  sourceEpoch : Epoch
  deriving DecidableEq, Repr

/-- An in-flight multi-hop digest represented by its contributing provenance entries. -/
abbrev Digest := List ProvEntry

/-- Asynchronous per-principal current epoch table (no global barrier required). -/
abbrev EpochMap := Principal → Epoch

/-- Per-principal, per-epoch effective recipient clearance for data owned by `p` at epoch `ep`. -/
abbrev ClearancePolicy := Principal → Epoch → Level

/-- Joined confidentiality label of a digest (AC-2 transitive label join). -/
def digestLabel : Digest → Level
  | []      => Level.pub
  | e :: es => Level.join e.label (digestLabel es)

/-- Naive hop-k monitor: checks only the joined label against a cached hop-1 clearance,
    ignoring per-principal mid-flight epoch bumps. -/
def naiveAllow (d : Digest) (cachedClearance : Level) : Bool :=
  Level.allow (digestLabel d) cachedClearance

/-- Freshness predicate for a single provenance entry against the current epoch map. -/
def entryFresh (cur : EpochMap) (e : ProvEntry) : Bool :=
  decide (cur e.principal ≤ e.sourceEpoch)

/-- Epoch-bound admissibility of a single provenance entry at delivery time. -/
def entryAllowed (cur : EpochMap) (clr : ClearancePolicy) (e : ProvEntry) : Bool :=
  entryFresh cur e && Level.allow e.label (clr e.principal (cur e.principal))

/-- Epoch-bound provenance monitor for an in-flight multi-hop digest (fail-closed on stale epochs). -/
def epochBoundAllow (cur : EpochMap) (clr : ClearancePolicy) (d : Digest) : Bool :=
  d.all (entryAllowed cur clr)

/-- Ground-truth current-epoch policy satisfaction: every contributing source entry
    is permitted under its owner's latest epoch clearance. -/
def policySatisfied (cur : EpochMap) (clr : ClearancePolicy) (d : Digest) : Prop :=
  ∀ e ∈ d, Level.allow e.label (clr e.principal (cur e.principal)) = true

/-- All provenance entries in a digest are fresh with respect to `cur`. -/
def allFresh (cur : EpochMap) (d : Digest) : Prop :=
  ∀ e ∈ d, cur e.principal ≤ e.sourceEpoch

/-- Asynchronous monotonicity of epoch maps: every principal's epoch is non-decreasing. -/
def EpochMonotone (cur1 cur2 : EpochMap) : Prop :=
  ∀ p, cur1 p ≤ cur2 p

/-- Policy tightening: moving from `cur1` to `cur2` never loosens effective clearance. -/
def PolicyTightening (cur1 cur2 : EpochMap) (clr : ClearancePolicy) : Prop :=
  ∀ p, Level.leq (clr p (cur2 p)) (clr p (cur1 p)) = true

/-- Asynchronous downstream re-evaluation: refreshes provenance epochs to `cur`
    so that `epochBoundAllow` re-checks every entry against the latest policy. -/
def reEvaluateEntry (cur : EpochMap) (e : ProvEntry) : ProvEntry :=
  { e with sourceEpoch := cur e.principal }

def reEvaluateDigest (cur : EpochMap) (d : Digest) : Digest :=
  d.map (reEvaluateEntry cur)

/-- Gated delivery returning `some payload` iff `epochBoundAllow` succeeds. -/
def deliverIfAllowed {α : Type} (cur : EpochMap) (clr : ClearancePolicy)
    (d : Digest) (payload : α) : Option α :=
  if epochBoundAllow cur clr d then some payload else none

/-! ### Helper Lemmas on `digestLabel` and `entryAllowed` -/

theorem digestLabel_nil : digestLabel [] = Level.pub := rfl

theorem digestLabel_cons (e : ProvEntry) (es : Digest) :
    digestLabel (e :: es) = Level.join e.label (digestLabel es) := rfl

theorem level_join_assoc (a b c : Level) :
    Level.join (Level.join a b) c = Level.join a (Level.join b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem level_join_pub_left (a : Level) : Level.join Level.pub a = a := by
  cases a <;> decide

theorem level_join_pub_right (a : Level) : Level.join a Level.pub = a := by
  cases a <;> decide

theorem digestLabel_append (d1 d2 : Digest) :
    digestLabel (d1 ++ d2) = Level.join (digestLabel d1) (digestLabel d2) := by
  induction d1 with
  | nil =>
    simp [digestLabel, level_join_pub_left]
  | cons e es ih =>
    simp [digestLabel, ih, level_join_assoc]

theorem leq_digestLabel_of_mem {e : ProvEntry} {d : Digest} (h : e ∈ d) :
    Level.leq e.label (digestLabel d) = true := by
  induction d with
  | nil => cases h
  | cons x xs ih =>
    simp [digestLabel]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Level.leq_join_left e.label (digestLabel xs)
    · exact Level.leq_trans (ih hmem) (Level.leq_join_right x.label (digestLabel xs))

theorem entryAllowed_iff (cur : EpochMap) (clr : ClearancePolicy) (e : ProvEntry) :
    entryAllowed cur clr e = true ↔
      (cur e.principal ≤ e.sourceEpoch ∧ Level.allow e.label (clr e.principal (cur e.principal)) = true) := by
  simp [entryAllowed, entryFresh]

/-! ### T7.1 — Stale-Epoch Multi-Hop Leak Witness -/

/-- Counterexample witness setup for single-principal mid-flight revocation. -/
private def wCur0 : EpochMap := fun _ => 0
private def wCur1 : EpochMap := fun p => if p == 0 then 1 else 0
private def wClr : ClearancePolicy := fun p ep =>
  if p == 0 then
    if ep == 0 then Level.confidential else Level.pub
  else
    Level.internal

private def wEntry0 : ProvEntry :=
  { principal := 0, label := Level.confidential, sourceEpoch := 0 }

private def wEntry1 : ProvEntry :=
  { principal := 1, label := Level.internal, sourceEpoch := 0 }

/-- **Theorem T7.1 (Stale-Epoch Multi-Hop Leak Witness).**
    There exists a digest authorized at hop 1 (epoch 0) such that after a mid-flight
    epoch bump (epoch 0 → 1) tightening principal 0's clearance from `confidential` to `pub`:
    (1) the digest was valid at hop 1,
    (2) the naive label-only hop-2 monitor still allows delivery (leaking the revoked secret),
    (3) the current-epoch policy is violated, and
    (4) the epoch-bound provenance monitor rejects delivery. -/
theorem T7_1_stale_epoch_multihop_leak_witness :
    ∃ (cur0 cur1 : EpochMap) (clr : ClearancePolicy) (d : Digest),
      EpochMonotone cur0 cur1 ∧
      epochBoundAllow cur0 clr d = true ∧
      naiveAllow d (clr 0 (cur0 0)) = true ∧
      ¬ policySatisfied cur1 clr d ∧
      epochBoundAllow cur1 clr d = false := by
  refine ⟨wCur0, wCur1, wClr, [wEntry0], ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    cases p <;> simp [wCur0, wCur1]
  · decide
  · decide
  · intro hsat
    have h := hsat wEntry0 (List.Mem.head [])
    simp [wEntry0, wCur1, wClr, Level.allow, Level.leq, Level.rank] at h
  · decide

/-- **Theorem T7.1b (Partial Cross-Principal Revocation Leak Witness).**
    When a merged cross-principal digest combines an entry from principal 0 (revoked mid-flight)
    and an entry from principal 1 (unrevoked), the naive monitor leaks the merged digest while
    `epochBoundAllow` fails closed. -/
theorem T7_1_partial_multi_principal_revocation_witness :
    ∃ (cur0 cur1 : EpochMap) (clr : ClearancePolicy) (d : Digest),
      EpochMonotone cur0 cur1 ∧
      epochBoundAllow cur0 clr d = true ∧
      naiveAllow d (clr 0 (cur0 0)) = true ∧
      ¬ policySatisfied cur1 clr d ∧
      epochBoundAllow cur1 clr d = false := by
  refine ⟨wCur0, wCur1, wClr, [wEntry0, wEntry1], ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    cases p <;> simp [wCur0, wCur1]
  · decide
  · decide
  · intro hsat
    have h := hsat wEntry0 (List.Mem.head _)
    simp [wEntry0, wCur1, wClr, Level.allow, Level.leq, Level.rank] at h
  · decide

/-! ### T7.2 — Epoch-Bound Provenance Soundness under Mid-Flight Revocation -/

/-- **Theorem T7.2 (Epoch-Bound Provenance Soundness).**
    If `epochBoundAllow cur clr d = true`, then every provenance entry in `d` is fresh
    at `cur` and satisfies the current-epoch disclosure policy `clr`. -/
theorem T7_2_epoch_bound_soundness (cur : EpochMap) (clr : ClearancePolicy) (d : Digest)
    (h : epochBoundAllow cur clr d = true) :
    allFresh cur d ∧ policySatisfied cur clr d := by
  simp only [epochBoundAllow, List.all_eq_true] at h
  constructor
  · intro e he
    exact ((entryAllowed_iff cur clr e).mp (h e he)).1
  · intro e he
    exact ((entryAllowed_iff cur clr e).mp (h e he)).2

/-- **Theorem T7.2b (Fail-Closed Rejection of Stale-Epoch Digests).**
    If any provenance entry in an in-flight digest has `sourceEpoch < cur principal`,
    then `epochBoundAllow` strictly rejects delivery (without requiring global locking). -/
theorem T7_2_midflight_revocation_fail_closed (cur : EpochMap) (clr : ClearancePolicy)
    (d : Digest) {e : ProvEntry} (he : e ∈ d) (hstale : e.sourceEpoch < cur e.principal) :
    epochBoundAllow cur clr d = false := by
  cases h : epochBoundAllow cur clr d with
  | false => rfl
  | true =>
    have hfresh := (T7_2_epoch_bound_soundness cur clr d h).1 e he
    exact absurd hfresh (Nat.not_le_of_gt hstale)

/-- **Theorem T7.2c (Asynchronous Epoch Bump Forces Re-Evaluation).**
    If a digest carries an entry tagged at `cur1 p` and principal `p` asynchronously bumps
    its epoch to `cur2 p > cur1 p`, the in-flight digest cannot pass `epochBoundAllow cur2 clr`. -/
theorem T7_2_async_bump_forces_reeval (cur1 cur2 : EpochMap) (clr : ClearancePolicy)
    (d : Digest) {e : ProvEntry} (he : e ∈ d)
    (htag : e.sourceEpoch = cur1 e.principal)
    (hbump : cur1 e.principal < cur2 e.principal) :
    epochBoundAllow cur2 clr d = false := by
  apply T7_2_midflight_revocation_fail_closed cur2 clr d he
  rw [htag]
  exact hbump

/-- **Theorem T7.2d (Re-Evaluation Soundness & Completeness).**
    Refreshing a stale digest's provenance epochs to `cur` via `reEvaluateDigest` passes
    `epochBoundAllow` if and only if the digest satisfies the latest policy `policySatisfied cur clr d`. -/
theorem T7_2_reevaluation_soundness (cur : EpochMap) (clr : ClearancePolicy) (d : Digest) :
    epochBoundAllow cur clr (reEvaluateDigest cur d) = true ↔ policySatisfied cur clr d := by
  simp only [epochBoundAllow, reEvaluateDigest, List.all_eq_true, List.mem_map, policySatisfied]
  constructor
  · intro h e he
    have h1 := h (reEvaluateEntry cur e) ⟨e, he, rfl⟩
    exact ((entryAllowed_iff cur clr (reEvaluateEntry cur e)).mp h1).2
  · intro h x hx
    rcases hx with ⟨e, he, rfl⟩
    rw [entryAllowed_iff]
    exact ⟨Nat.le_refl _, h e he⟩

/-- **Theorem T7.2e (Stale-Secret Observational Noninterference).**
    If an in-flight digest contains a stale provenance entry (`e.sourceEpoch < cur e.principal`),
    then for any two secret payloads `s1, s2`, the downstream gated delivery is identically `none`. -/
theorem T7_2_noninterference_stale_secret {α : Type} (cur : EpochMap) (clr : ClearancePolicy)
    (d : Digest) {e : ProvEntry} (he : e ∈ d) (hstale : e.sourceEpoch < cur e.principal)
    (s1 s2 : α) :
    deliverIfAllowed cur clr d s1 = deliverIfAllowed cur clr d s2 ∧
    deliverIfAllowed cur clr d s1 = none := by
  have hfalse := T7_2_midflight_revocation_fail_closed cur clr d he hstale
  simp [deliverIfAllowed, hfalse]

/-! ### T7.3 — Compositional Epoch-Monotonicity across Cross-Principal Digests -/

/-- **Theorem T7.3 (Cross-Principal Digest Merge Equivalence).**
    Merging two digests `d1 ++ d2` is epoch-bound valid at delivery time if and only if
    both `d1` and `d2` are individually epoch-bound valid at delivery time. -/
theorem T7_3_cross_principal_merge_iff (cur : EpochMap) (clr : ClearancePolicy)
    (d1 d2 : Digest) :
    epochBoundAllow cur clr (d1 ++ d2) = true ↔
      (epochBoundAllow cur clr d1 = true ∧ epochBoundAllow cur clr d2 = true) := by
  simp [epochBoundAllow, List.all_append]

/-- **Theorem T7.3b (Asynchronous Epoch & Policy-Tightening Monotonicity).**
    Under arbitrary asynchronous epoch bumps (`EpochMonotone cur1 cur2`) and policy tightening
    (`PolicyTightening cur1 cur2 clr`), any digest valid at `cur2` was already valid at `cur1`.
    Contrapositively, tightening epochs or clearances can never newly admit a denied digest. -/
theorem T7_3_asynchronous_epoch_monotonicity (cur1 cur2 : EpochMap) (clr : ClearancePolicy)
    (d : Digest)
    (hmono : EpochMonotone cur1 cur2)
    (htight : PolicyTightening cur1 cur2 clr)
    (hallow2 : epochBoundAllow cur2 clr d = true) :
    epochBoundAllow cur1 clr d = true := by
  simp only [epochBoundAllow, List.all_eq_true] at hallow2 ⊢
  intro e he
  have ⟨hfresh2, hpol2⟩ := (entryAllowed_iff cur2 clr e).mp (hallow2 e he)
  rw [entryAllowed_iff]
  constructor
  · exact Nat.le_trans (hmono e.principal) hfresh2
  · exact Level.leq_trans hpol2 (htight e.principal)

/-- **Theorem T7.3c (Zero-Lock Locality for Unaffected Principals).**
    If `cur2` only bumps epochs of principals that do not contribute to `d`,
    then `epochBoundAllow` is preserved without stalling or locking unaffected digests. -/
theorem T7_3_unaffected_principals_preserved (cur1 cur2 : EpochMap) (clr : ClearancePolicy)
    (d : Digest)
    (hunaff : ∀ e ∈ d, cur2 e.principal = cur1 e.principal)
    (hallow1 : epochBoundAllow cur1 clr d = true) :
    epochBoundAllow cur2 clr d = true := by
  simp only [epochBoundAllow, List.all_eq_true] at hallow1 ⊢
  intro e he
  have h1 := hallow1 e he
  have heq := hunaff e he
  simpa [entryAllowed, entryFresh, heq] using h1

/-- **Theorem T7.3d (N-Hop Compositional Chain Soundness).**
    Flattening an arbitrary list of in-flight digests across `n` hops is epoch-bound valid
    if and only if every constituent digest is epoch-bound valid at delivery time. -/
theorem T7_3_n_hop_chain_soundness (cur : EpochMap) (clr : ClearancePolicy)
    (digests : List Digest) :
    epochBoundAllow cur clr digests.flatten = true ↔
      ∀ d ∈ digests, epochBoundAllow cur clr d = true := by
  induction digests with
  | nil =>
    simp [epochBoundAllow]
  | cons d ds ih =>
    simp only [List.flatten_cons, T7_3_cross_principal_merge_iff, ih, List.mem_cons,
      forall_eq_or_imp]

end AC.CrossHopRevocation
