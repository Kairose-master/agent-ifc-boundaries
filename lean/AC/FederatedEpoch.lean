/-
  AC.FederatedEpoch — Byzantine / Split-Brain Epoch Table Divergence Across Federated Relays (H-24).

  Composes AC-3 (Epoch Revocation) and AC-5 (Cross-Principal Composition) across partitioned
  federated multi-hop relays without global synchronous locking.

  Theorems:
    split_brain_naive_leak — Minimal counterexample: a partitioned relay relying solely on its
      stale local epoch view accepts a revoked principal's digest while another relay has already
      advanced that principal's epoch.
    T8.1 — Causal Gossip Merge Algebra & Watermark Dominance (joinVec assoc/comm/idem/monotone,
      effectiveView dominates localView, verified watermark, and quorum floor).
    T8.2 — Federated Split-Brain Noninterference & Fail-Closed Soundness (forged watermark or
      invalid quorum fails closed; any entry stale against local, watermark, or quorum floor is
      rejected; policy-tightening monotonicity).
    T8.3 — Federated Clean Completeness, Digest Merge Composition & Multi-Relay Chain Soundness
      (valid signatures + fresh provenance epochs + valid clearance guarantee acceptance;
      multi-relay federated chains preserve stale-provenance noninterference inductively).

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.Lattice

namespace AC.FederatedEpoch

open AC

/-- Principal identifier. -/
abbrev Principal := Nat

/-- Monotonically increasing per-principal policy/clearance epoch. -/
abbrev Epoch := Nat

/-- Per-principal epoch vector held by a relay, watermark, or quorum attestation. -/
abbrev EpochVec := Principal → Epoch

/-- Per-principal, per-epoch effective clearance policy. -/
abbrev ClearancePolicy := Principal → Epoch → Level

/-- Provenance entry stamped with its owning principal, confidentiality label, and source epoch. -/
structure ProvEntry where
  principal   : Principal
  label       : Level
  sourceEpoch : Epoch
  deriving DecidableEq, Repr

/-- Multi-hop digest represented by its contributing provenance entries. -/
abbrev Digest := List ProvEntry

/-- Signed epoch-vector watermark carried across federated relays via causal gossip. -/
structure Watermark where
  epochs   : EpochVec
  sigValid : Bool

/-- Pointwise partial order on epoch vectors: `v1` is dominated by `v2`. -/
def VecLeq (v1 v2 : EpochVec) : Prop :=
  ∀ p, v1 p ≤ v2 p

/-- Pointwise-max causal gossip merge of two epoch vectors (no global synchronous lock). -/
def joinVec (v1 v2 : EpochVec) : EpochVec :=
  fun p => Nat.max (v1 p) (v2 p)

/-- Effective federated epoch view combining local view, incoming watermark, and quorum floor. -/
def effectiveView (localView : EpochVec) (wm : Watermark) (qFloor : EpochVec) : EpochVec :=
  joinVec localView (joinVec wm.epochs qFloor)

/-- Policy tightening: advancing from `v1` to `v2` never loosens effective clearance. -/
def PolicyTightening (v1 v2 : EpochVec) (clr : ClearancePolicy) : Prop :=
  ∀ p, Level.leq (clr p (v2 p)) (clr p (v1 p)) = true

/-- Entry freshness against an epoch vector. -/
def entryFresh (v : EpochVec) (e : ProvEntry) : Bool :=
  decide (v e.principal ≤ e.sourceEpoch)

/-- Entry admissibility under an epoch vector and clearance policy. -/
def entryAllowed (v : EpochVec) (clr : ClearancePolicy) (e : ProvEntry) : Bool :=
  entryFresh v e && Level.allow e.label (clr e.principal (v e.principal))

/-- Naive partitioned relay monitor: consults only its local epoch view, ignoring peer
    watermarks and quorum floors. -/
def naiveSplitBrainAllow (localView : EpochVec) (clr : ClearancePolicy) (d : Digest) : Bool :=
  d.all (entryAllowed localView clr)

/-- Federated epoch-vector watermark & causal gossip gate (fail-closed on signature/quorum). -/
def allowFederated (localView : EpochVec) (wm : Watermark) (qFloor : EpochVec)
    (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest) : Bool :=
  wm.sigValid && quorumValid && d.all (entryAllowed (effectiveView localView wm qFloor) clr)

/-- Single relay hop specification in a federated multi-relay chain. -/
structure RelayHop where
  localView   : EpochVec
  wm          : Watermark
  qFloor      : EpochVec
  quorumValid : Bool
  clr         : ClearancePolicy

/-- Inductive acceptance across a federated multi-relay chain where each hop merges the
    running causal gossip watermark via `joinVec` and enforces `allowFederated`. -/
def allowFederatedChain (runningWm : EpochVec) : List RelayHop → Digest → Bool
  | [], _ => true
  | h :: hs, d =>
      let mergedWm : Watermark := { epochs := joinVec runningWm h.wm.epochs, sigValid := h.wm.sigValid }
      allowFederated h.localView mergedWm h.qFloor h.quorumValid h.clr d &&
      allowFederatedChain (effectiveView h.localView mergedWm h.qFloor) hs d

/-! ### Minimal Split-Brain Counterexample -/

/-- Minimal split-brain witness: relay R2 holds stale local epoch 1 for principal 0 while
    relay R1 has already bumped principal 0 to epoch 2 (tightening clearance from confidential
    to pub) and propagated a signed watermark. Naive local-only enforcement leaks (returns true),
    whereas `allowFederated` rejects (returns false). -/
theorem split_brain_naive_leak :
    ∃ (localView : EpochVec) (wm : Watermark) (qFloor : EpochVec)
      (clr : ClearancePolicy) (d : Digest),
      wm.sigValid = true ∧
      naiveSplitBrainAllow localView clr d = true ∧
      allowFederated localView wm qFloor true clr d = false := by
  refine ⟨
    fun _ => 1,
    { epochs := fun p => if p = 0 then 2 else 1, sigValid := true },
    fun _ => 1,
    fun p ep => if p = 0 ∧ ep ≥ 2 then Level.pub else Level.confidential,
    [{ principal := 0, label := Level.confidential, sourceEpoch := 1 }],
    rfl, ?_, ?_⟩
  · decide
  · decide

/-! ### T8.1 — Causal Gossip Merge Algebra & Watermark Dominance -/

/-- T8.1a: Pointwise-max causal gossip merge is associative. -/
theorem T8_1_joinVec_assoc (a b c : EpochVec) :
    joinVec (joinVec a b) c = joinVec a (joinVec b c) := by
  funext p
  simp [joinVec, Nat.max_assoc]

/-- T8.1b: Pointwise-max causal gossip merge is commutative. -/
theorem T8_1_joinVec_comm (a b : EpochVec) :
    joinVec a b = joinVec b a := by
  funext p
  simp [joinVec, Nat.max_comm]

/-- T8.1c: Pointwise-max causal gossip merge is idempotent. -/
theorem T8_1_joinVec_idem (a : EpochVec) :
    joinVec a a = a := by
  funext p
  simp [joinVec]

/-- T8.1d: Pointwise-max gossip merge is monotonically non-decreasing on the left operand. -/
theorem T8_1_joinVec_mono_left (a b : EpochVec) :
    VecLeq a (joinVec a b) := by
  intro p
  exact Nat.le_max_left (a p) (b p)

/-- T8.1e: Pointwise-max gossip merge is monotonically non-decreasing on the right operand. -/
theorem T8_1_joinVec_mono_right (a b : EpochVec) :
    VecLeq b (joinVec a b) := by
  intro p
  exact Nat.le_max_right (a p) (b p)

/-- T8.1f: Pointwise-max gossip merge preserves the pointwise partial order `VecLeq`. -/
theorem T8_1_joinVec_preserve_leq {a1 a2 b1 b2 : EpochVec}
    (ha : VecLeq a1 a2) (hb : VecLeq b1 b2) :
    VecLeq (joinVec a1 b1) (joinVec a2 b2) := by
  intro p
  exact Nat.max_le.mpr ⟨Nat.le_trans (ha p) (Nat.le_max_left _ _),
                        Nat.le_trans (hb p) (Nat.le_max_right _ _)⟩

/-- T8.1g: `effectiveView` simultaneously dominates the relay's local view, the incoming
    watermark vector, and the verified quorum floor for every principal. -/
theorem T8_1_effectiveView_dominates_all (localView : EpochVec) (wm : Watermark) (qFloor : EpochVec) :
    VecLeq localView (effectiveView localView wm qFloor) ∧
    VecLeq wm.epochs (effectiveView localView wm qFloor) ∧
    VecLeq qFloor (effectiveView localView wm qFloor) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact Nat.le_max_left _ _
  · intro p
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · intro p
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-! ### T8.2 — Federated Split-Brain Noninterference & Fail-Closed Soundness -/

/-- T8.2a: Forged or unsigned watermark fails closed unconditionally. -/
theorem T8_2_forged_watermark_fail_closed (localView : EpochVec) (wm : Watermark)
    (qFloor : EpochVec) (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest)
    (hforged : wm.sigValid = false) :
    allowFederated localView wm qFloor quorumValid clr d = false := by
  simp [allowFederated, hforged]

/-- T8.2b: Invalid or insufficient quorum attestation fails closed unconditionally. -/
theorem T8_2_invalid_quorum_fail_closed (localView : EpochVec) (wm : Watermark)
    (qFloor : EpochVec) (clr : ClearancePolicy) (d : Digest) :
    allowFederated localView wm qFloor false clr d = false := by
  simp [allowFederated]

/-- Helper: if any entry is strictly below `v`, `d.all (entryAllowed v clr)` is false. -/
theorem all_entryAllowed_false_of_stale {v : EpochVec} {clr : ClearancePolicy} {d : Digest}
    {e : ProvEntry} (he : e ∈ d) (hstale : e.sourceEpoch < v e.principal) :
    d.all (entryAllowed v clr) = false := by
  cases h : d.all (entryAllowed v clr)
  · rfl
  · exfalso
    have hall := List.all_eq_true.mp h e he
    simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq] at hall
    exact Nat.not_le_of_gt hstale hall.1

/-- T8.2c: Any digest entry stale relative to the relay's local view is rejected. -/
theorem T8_2_stale_against_local_denied (localView : EpochVec) (wm : Watermark)
    (qFloor : EpochVec) (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest)
    {e : ProvEntry} (he : e ∈ d) (hstale : e.sourceEpoch < localView e.principal) :
    allowFederated localView wm qFloor quorumValid clr d = false := by
  have hdom := (T8_1_effectiveView_dominates_all localView wm qFloor).1 e.principal
  have hlt : e.sourceEpoch < effectiveView localView wm qFloor e.principal :=
    Nat.lt_of_lt_of_le hstale hdom
  simp [allowFederated, all_entryAllowed_false_of_stale he hlt]

/-- T8.2d: Any digest entry stale relative to the signed peer watermark is rejected,
    closing the split-brain window even when `localView` is stale. -/
theorem T8_2_stale_against_watermark_denied (localView : EpochVec) (wm : Watermark)
    (qFloor : EpochVec) (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest)
    {e : ProvEntry} (he : e ∈ d) (hstale : e.sourceEpoch < wm.epochs e.principal) :
    allowFederated localView wm qFloor quorumValid clr d = false := by
  have hdom := (T8_1_effectiveView_dominates_all localView wm qFloor).2.1 e.principal
  have hlt : e.sourceEpoch < effectiveView localView wm qFloor e.principal :=
    Nat.lt_of_lt_of_le hstale hdom
  simp [allowFederated, all_entryAllowed_false_of_stale he hlt]

/-- T8.2e: Any digest entry stale relative to the quorum floor is rejected,
    closing the split-brain window even if both `localView` and `wm` lag behind quorum. -/
theorem T8_2_stale_against_quorum_floor_denied (localView : EpochVec) (wm : Watermark)
    (qFloor : EpochVec) (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest)
    {e : ProvEntry} (he : e ∈ d) (hstale : e.sourceEpoch < qFloor e.principal) :
    allowFederated localView wm qFloor quorumValid clr d = false := by
  have hdom := (T8_1_effectiveView_dominates_all localView wm qFloor).2.2 e.principal
  have hlt : e.sourceEpoch < effectiveView localView wm qFloor e.principal :=
    Nat.lt_of_lt_of_le hstale hdom
  simp [allowFederated, all_entryAllowed_false_of_stale he hlt]

/-- T8.2f (Main Federated Split-Brain Noninterference Theorem):
    If `allowFederated` accepts a digest, then (1) watermark signature and quorum attestation
    are both valid, (2) every provenance entry's sourceEpoch dominates localView, watermark,
    and quorumFloor simultaneously, and (3) every provenance entry satisfies the clearance
    policy at the effective epoch. -/
theorem T8_2_federated_split_brain_noninterference
    (localView : EpochVec) (wm : Watermark) (qFloor : EpochVec)
    (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest)
    (hallow : allowFederated localView wm qFloor quorumValid clr d = true) :
    wm.sigValid = true ∧
    quorumValid = true ∧
    (∀ e ∈ d,
      localView e.principal ≤ e.sourceEpoch ∧
      wm.epochs e.principal ≤ e.sourceEpoch ∧
      qFloor e.principal ≤ e.sourceEpoch ∧
      Level.allow e.label (clr e.principal (effectiveView localView wm qFloor e.principal)) = true) := by
  simp only [allowFederated, Bool.and_eq_true] at hallow
  rcases hallow with ⟨⟨hsig, hq⟩, hall⟩
  refine ⟨hsig, hq, ?_⟩
  intro e he
  have hent := List.all_eq_true.mp hall e he
  simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq] at hent
  have hdom := T8_1_effectiveView_dominates_all localView wm qFloor
  exact ⟨Nat.le_trans (hdom.1 e.principal) hent.1,
         Nat.le_trans (hdom.2.1 e.principal) hent.1,
         Nat.le_trans (hdom.2.2 e.principal) hent.1,
         hent.2⟩

/-- Helper: Level.allow is transitive with Level.leq on the clearance side. -/
theorem level_allow_mono_clearance {lbl c1 c2 : Level}
    (ha : Level.allow lbl c2 = true) (hle : Level.leq c2 c1 = true) :
    Level.allow lbl c1 = true := by
  simp only [Level.allow, Level.leq, decide_eq_true_eq] at ha hle ⊢
  exact Nat.le_trans ha hle

/-- T8.2g: Monotonicity under causal gossip advancement and policy tightening:
    advancing localView, watermark, or quorumFloor under a tightening policy can never
    cause a previously rejected digest to become accepted. -/
theorem T8_2_gossip_advancement_monotonicity
    (l1 l2 : EpochVec) (wm1 wm2 : Watermark) (q1 q2 : EpochVec)
    (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest)
    (hsig : wm2.sigValid = true → wm1.sigValid = true)
    (hl : VecLeq l1 l2) (hw : VecLeq wm1.epochs wm2.epochs) (hq : VecLeq q1 q2)
    (htight : PolicyTightening (effectiveView l1 wm1 q1) (effectiveView l2 wm2 q2) clr)
    (hallow2 : allowFederated l2 wm2 q2 quorumValid clr d = true) :
    allowFederated l1 wm1 q1 quorumValid clr d = true := by
  simp only [allowFederated, Bool.and_eq_true] at hallow2 ⊢
  rcases hallow2 with ⟨⟨hsig2, hqv⟩, hall2⟩
  refine ⟨⟨hsig hsig2, hqv⟩, ?_⟩
  rw [List.all_eq_true]
  intro e he
  have hent2 := List.all_eq_true.mp hall2 e he
  simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq] at hent2 ⊢
  have heff : VecLeq (effectiveView l1 wm1 q1) (effectiveView l2 wm2 q2) :=
    T8_1_joinVec_preserve_leq hl (T8_1_joinVec_preserve_leq hw hq)
  exact ⟨Nat.le_trans (heff e.principal) hent2.1,
         level_allow_mono_clearance hent2.2 (htight e.principal)⟩

/-! ### T8.3 — Federated Clean Completeness, Merge & Multi-Relay Chain Composition -/

/-- T8.3a (Clean Completeness): valid watermark signature + valid quorum attestation +
    fresh provenance epochs (`>= effectiveView`) + valid clearance guarantee acceptance. -/
theorem T8_3_federated_clean_completeness
    (localView : EpochVec) (wm : Watermark) (qFloor : EpochVec)
    (quorumValid : Bool) (clr : ClearancePolicy) (d : Digest)
    (hsig : wm.sigValid = true)
    (hq : quorumValid = true)
    (hfresh : ∀ e ∈ d, effectiveView localView wm qFloor e.principal ≤ e.sourceEpoch)
    (hclr : ∀ e ∈ d, Level.allow e.label (clr e.principal (effectiveView localView wm qFloor e.principal)) = true) :
    allowFederated localView wm qFloor quorumValid clr d = true := by
  simp only [allowFederated, hsig, hq, Bool.true_and]
  rw [List.all_eq_true]
  intro e he
  simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hfresh e he, hclr e he⟩

/-- T8.3b (Cross-Principal Digest Merge Equivalence): merging two digests under federated
    enforcement succeeds iff both component digests succeed individually. -/
theorem T8_3_digest_merge_iff
    (localView : EpochVec) (wm : Watermark) (qFloor : EpochVec)
    (quorumValid : Bool) (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowFederated localView wm qFloor quorumValid clr (d1 ++ d2) = true ↔
    (allowFederated localView wm qFloor quorumValid clr d1 = true ∧
     allowFederated localView wm qFloor quorumValid clr d2 = true) := by
  simp only [allowFederated, List.all_append, Bool.and_eq_true]
  constructor
  · intro ⟨⟨hs, hq⟩, h1, h2⟩
    exact ⟨⟨⟨hs, hq⟩, h1⟩, ⟨⟨hs, hq⟩, h2⟩⟩
  · intro ⟨⟨⟨hs, hq⟩, h1⟩, ⟨_, h2⟩⟩
    exact ⟨⟨hs, hq⟩, h1, h2⟩

/-- T8.3c (Multi-Relay Federated Chain Noninterference):
    Inductively across any finite chain of federated relays performing causal gossip merge,
    if `allowFederatedChain` accepts a digest `d`, then every relay hop in the chain had
    valid signatures/quorum and every provenance entry in `d` dominated that hop's local view,
    watermark, quorum floor, and the initial running gossip watermark. -/
theorem T8_3_federated_chain_noninterference
    (hops : List RelayHop) (runningWm : EpochVec) (d : Digest)
    (hchain : allowFederatedChain runningWm hops d = true) :
    ∀ h ∈ hops,
      h.wm.sigValid = true ∧
      h.quorumValid = true ∧
      (∀ e ∈ d,
        h.localView e.principal ≤ e.sourceEpoch ∧
        h.wm.epochs e.principal ≤ e.sourceEpoch ∧
        h.qFloor e.principal ≤ e.sourceEpoch ∧
        runningWm e.principal ≤ e.sourceEpoch) := by
  induction hops generalizing runningWm with
  | nil =>
      intro h hh
      cases hh
  | cons hd tl ih =>
      simp only [allowFederatedChain, Bool.and_eq_true] at hchain
      rcases hchain with ⟨hhead, htail⟩
      have hspec := T8_2_federated_split_brain_noninterference
        hd.localView { epochs := joinVec runningWm hd.wm.epochs, sigValid := hd.wm.sigValid }
        hd.qFloor hd.quorumValid hd.clr d hhead
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hmem
      · refine ⟨hspec.1, hspec.2.1, ?_⟩
        intro e he
        have heSpec := hspec.2.2 e he
        refine ⟨heSpec.1, ?_, heSpec.2.2.1, ?_⟩
        · exact Nat.le_trans (Nat.le_max_right _ _) heSpec.2.1
        · exact Nat.le_trans (Nat.le_max_left _ _) heSpec.2.1
      · have htl := ih (effectiveView hd.localView
          { epochs := joinVec runningWm hd.wm.epochs, sigValid := hd.wm.sigValid }
          hd.qFloor) htail h hmem
        refine ⟨htl.1, htl.2.1, ?_⟩
        intro e he
        have heTl := htl.2.2 e he
        have hdom := (T8_1_effectiveView_dominates_all hd.localView
          { epochs := joinVec runningWm hd.wm.epochs, sigValid := hd.wm.sigValid }
          hd.qFloor).2.1 e.principal
        have hrun : runningWm e.principal ≤ effectiveView hd.localView
            { epochs := joinVec runningWm hd.wm.epochs, sigValid := hd.wm.sigValid }
            hd.qFloor e.principal :=
          Nat.le_trans (Nat.le_max_left _ _) hdom
        exact ⟨heTl.1, heTl.2.1, heTl.2.2.1, Nat.le_trans hrun heTl.2.2.2⟩

end AC.FederatedEpoch
