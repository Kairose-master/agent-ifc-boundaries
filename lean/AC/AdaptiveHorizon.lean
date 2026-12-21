/-
  AC.AdaptiveHorizon — Adaptive Weak-Subjectivity Horizon Calibration under
  Heterogeneous Signer-Churn & Variable Unbonding Windows (H-46, AC-16).

  Extends AC.WeakSubjectivity (H-44, AC-15) by replacing a static initial-epoch
  unbonding horizon with per-link adaptive slashability, minimum unbonding floor
  enforcement, per-link and cumulative signer-churn budgets, and monotone
  effective chain expiry deadlines D(chain) = min_i (link_i.fromEpoch + u_i).

  Theorems:
    T16.1 — Adaptive Per-Link Horizon Soundness & Static-Horizon Counterexample.
    T16.2 — Monotone Deadline Tightening & Chain-Extension Preservation.
    T16.3 — Cross-Verifier Adaptive Horizon Agreement & Fail-Closed Rejection Determinism.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.WeakSubjectivity

namespace AC.AdaptiveHorizon

open AC
open AC.FederatedEpoch
open AC.GossipEclipse
open AC.ClockSkewLease
open AC.ByzantineQuorumClock
open AC.EquivocationQuorumClock
open AC.ReconfigurableQuorumClock
open AC.ChainedHandoffLightClient
open AC.WeakSubjectivity

/-- A handoff link annotated with its per-link unbonding window u_i and signer churn c_i. -/
structure AdaptiveHandoffLink where
  link             : HandoffLink
  unbondingHorizon : Nat
  linkChurn        : Nat
deriving DecidableEq, Repr

/-- Policy parameters for adaptive weak-subjectivity horizon calibration. -/
structure AdaptiveHorizonPolicy where
  minUnbond     : Nat
  maxLinkChurn  : Nat
  maxTotalChurn : Nat
deriving DecidableEq, Repr

/-- Full input to the AC-16 adaptive weak-subjectivity horizon gate. -/
structure AdaptiveHorizonInput where
  ws             : WeakSubjectivityInput
  policy         : AdaptiveHorizonPolicy
  adaptiveChainA : List AdaptiveHandoffLink
  adaptiveChainB : List AdaptiveHandoffLink
deriving DecidableEq, Repr

/-- Deterministic verdict / rejection reason codes matching Rust & Node enforcement. -/
inductive AdaptiveRejectCode where
  | ok
  | unbondingFloorViolated
  | linkChurnLimitExceeded
  | cumulativeChurnBudgetExceeded
  | adaptiveHorizonExceeded
  | chainDeadlineExpired
  | weakSubjectivityRejected
deriving DecidableEq, Repr

/-- Effective expiry deadline of a single link: fromEpoch + unbondingHorizon. -/
def linkDeadline (l : AdaptiveHandoffLink) : Nat :=
  l.link.fromEpoch + l.unbondingHorizon

/-- Effective chain expiry deadline D(chain) = min_{i} (link_i.fromEpoch + u_i),
    anchored at `base` for the empty chain. -/
def effectiveDeadline (base : Nat) : List AdaptiveHandoffLink → Nat
  | []      => base
  | l :: ls => Nat.min (linkDeadline l) (effectiveDeadline base ls)

/-- Minimum per-link unbonding window across a chain (with `fallback` for empty). -/
def minLinkUnbonding (fallback : Nat) : List AdaptiveHandoffLink → Nat
  | []      => fallback
  | l :: ls => Nat.min l.unbondingHorizon (minLinkUnbonding fallback ls)

/-- Cumulative signer churn across a handoff chain. -/
def totalChurn : List AdaptiveHandoffLink → Nat
  | []      => 0
  | l :: ls => l.linkChurn + totalChurn ls

/-- Posterior-corruption predicate for an intermediate link at targetEpoch:
    its signing roster has unbonded before targetEpoch. -/
def linkPosteriorCorruptible (targetEpoch : Nat) (l : AdaptiveHandoffLink) : Prop :=
  targetEpoch - l.link.fromEpoch > l.unbondingHorizon

/-- Exact per-link slashability predicate at targetEpoch. -/
def perLinkSlashable (targetEpoch : Nat) (l : AdaptiveHandoffLink) : Prop :=
  targetEpoch - l.link.fromEpoch ≤ l.unbondingHorizon

/-- Boolean check that a single link satisfies floor, churn, and target/current deadlines. -/
def linkAdaptiveOk
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (l : AdaptiveHandoffLink) : Bool :=
  decide (pol.minUnbond > 0) &&
  decide (l.unbondingHorizon ≥ pol.minUnbond) &&
  decide (l.linkChurn ≤ pol.maxLinkChurn) &&
  decide (targetEpoch ≤ linkDeadline l) &&
  decide (currentEpoch ≤ linkDeadline l)

/-- Boolean check that an entire chain satisfies adaptive horizon and churn invariants. -/
def chainAdaptiveOk
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) : Bool :=
  decide (pol.minUnbond > 0) &&
  chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) &&
  decide (totalChurn chain ≤ pol.maxTotalChurn)

/-- Deterministic fail-closed verdict code evaluator for a single verifier chain. -/
def adaptiveChainCode
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) (wsAllowed : Bool) : AdaptiveRejectCode :=
  if !(decide (pol.minUnbond > 0)) || chain.any (fun l => decide (l.unbondingHorizon < pol.minUnbond)) then
    .unbondingFloorViolated
  else if chain.any (fun l => decide (l.linkChurn > pol.maxLinkChurn)) then
    .linkChurnLimitExceeded
  else if decide (totalChurn chain > pol.maxTotalChurn) then
    .cumulativeChurnBudgetExceeded
  else if chain.any (fun l => decide (targetEpoch > linkDeadline l)) then
    .adaptiveHorizonExceeded
  else if chain.any (fun l => decide (currentEpoch > linkDeadline l)) then
    .chainDeadlineExpired
  else if !wsAllowed then
    .weakSubjectivityRejected
  else
    .ok

/-- Full AC-16 adaptive weak-subjectivity gate combining per-link adaptive calibration
    with AC-15 weak-subjectivity checkpoint verification. -/
def allowAdaptiveHorizon
    (inp : AdaptiveHorizonInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) : Bool :=
  decide (inp.adaptiveChainA.map (·.link) = inp.ws.chainA) &&
  decide (inp.adaptiveChainB.map (·.link) = inp.ws.chainB) &&
  chainAdaptiveOk inp.policy inp.ws.targetEpoch inp.ws.currentEpoch inp.adaptiveChainA &&
  chainAdaptiveOk inp.policy inp.ws.targetEpoch inp.ws.currentEpoch inp.adaptiveChainB &&
  allowWeakSubjectivity inp.ws nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d

-- ============================================================================
-- T16.1: Adaptive Per-Link Horizon Soundness & Static-Horizon Counterexample
-- ============================================================================

theorem T16_1_per_link_slashability_iff
    (targetEpoch : Nat) (l : AdaptiveHandoffLink) :
    targetEpoch ≤ linkDeadline l ↔ perLinkSlashable targetEpoch l := by
  unfold linkDeadline perLinkSlashable
  omega

theorem T16_1_all_links_slashable
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink)
    (h : chainAdaptiveOk pol targetEpoch currentEpoch chain = true) :
    ∀ l ∈ chain, perLinkSlashable targetEpoch l := by
  unfold chainAdaptiveOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro l hl
  have hlink := h.1.2 l hl
  unfold linkAdaptiveOk at hlink
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlink
  exact (T16_1_per_link_slashability_iff targetEpoch l).mp hlink.1.2

theorem T16_1_all_links_above_unbonding_floor
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink)
    (h : chainAdaptiveOk pol targetEpoch currentEpoch chain = true) :
    pol.minUnbond > 0 ∧ ∀ l ∈ chain, l.unbondingHorizon ≥ pol.minUnbond := by
  unfold chainAdaptiveOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_⟩
  intro l hl
  have hlink := h.1.2 l hl
  unfold linkAdaptiveOk at hlink
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlink
  exact hlink.1.1.1.2

theorem T16_1_all_links_within_churn_limit
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink)
    (h : chainAdaptiveOk pol targetEpoch currentEpoch chain = true) :
    ∀ l ∈ chain, l.linkChurn ≤ pol.maxLinkChurn := by
  unfold chainAdaptiveOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro l hl
  have hlink := h.1.2 l hl
  unfold linkAdaptiveOk at hlink
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlink
  exact hlink.1.1.2

theorem T16_1_total_churn_within_budget
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink)
    (h : chainAdaptiveOk pol targetEpoch currentEpoch chain = true) :
    totalChurn chain ≤ pol.maxTotalChurn := by
  unfold chainAdaptiveOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem T16_1_mid_chain_posterior_corruption_impossible
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink)
    (h : chainAdaptiveOk pol targetEpoch currentEpoch chain = true) :
    ∀ l ∈ chain, ¬ linkPosteriorCorruptible targetEpoch l := by
  intro l hl hcorr
  have hslash := T16_1_all_links_slashable pol targetEpoch currentEpoch chain h l hl
  unfold perLinkSlashable at hslash
  unfold linkPosteriorCorruptible at hcorr
  omega

private theorem minLinkUnbonding_le_mem
    (fallback : Nat) (chain : List AdaptiveHandoffLink) :
    ∀ l ∈ chain, minLinkUnbonding fallback chain ≤ l.unbondingHorizon := by
  induction chain with
  | nil => intro l hl; cases hl
  | cons hd tl ih =>
    intro l hl
    simp only [minLinkUnbonding]
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih l hmem)

theorem T16_1_conservative_global_bound_implies_per_link
    (checkpointEpoch targetEpoch fallback : Nat)
    (chain : List AdaptiveHandoffLink)
    (hfrom : ∀ l ∈ chain, checkpointEpoch ≤ l.link.fromEpoch)
    (hglobal : targetEpoch - checkpointEpoch ≤ minLinkUnbonding fallback chain) :
    ∀ l ∈ chain, perLinkSlashable targetEpoch l := by
  intro l hl
  have hge := hfrom l hl
  have hmin := minLinkUnbonding_le_mem fallback chain l hl
  unfold perLinkSlashable
  omega

theorem T16_1_allow_implies_ws_and_adaptive
    (inp : AdaptiveHorizonInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowAdaptiveHorizon inp nowTick deltaMax maxSkew expectedSeq
          viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    chainAdaptiveOk inp.policy inp.ws.targetEpoch inp.ws.currentEpoch inp.adaptiveChainA = true ∧
    chainAdaptiveOk inp.policy inp.ws.targetEpoch inp.ws.currentEpoch inp.adaptiveChainB = true ∧
    allowWeakSubjectivity inp.ws nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  unfold allowAdaptiveHorizon at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

-- ============================================================================
-- T16.2: Monotone Deadline Tightening & Chain-Extension Preservation
-- ============================================================================

theorem T16_2_effective_deadline_append
    (base : Nat) (chain : List AdaptiveHandoffLink) (newLink : AdaptiveHandoffLink) :
    effectiveDeadline base (chain ++ [newLink]) =
      Nat.min (effectiveDeadline base chain) (linkDeadline newLink) := by
  induction chain with
  | nil =>
    simp [effectiveDeadline, Nat.min_comm]
  | cons hd tl ih =>
    simp [effectiveDeadline, ih, Nat.min_assoc]

theorem T16_2_monotone_deadline_tightening
    (base : Nat) (chain : List AdaptiveHandoffLink) (newLink : AdaptiveHandoffLink) :
    effectiveDeadline base (chain ++ [newLink]) ≤ effectiveDeadline base chain := by
  rw [T16_2_effective_deadline_append]
  exact Nat.min_le_left _ _

theorem T16_2_monotone_deadline_prefix
    (base : Nat) (c1 c2 : List AdaptiveHandoffLink) :
    effectiveDeadline base (c1 ++ c2) ≤ effectiveDeadline base c1 := by
  induction c2 generalizing c1 with
  | nil => simp
  | cons hd tl ih =>
    have hstep : effectiveDeadline base (c1 ++ [hd]) ≤ effectiveDeadline base c1 :=
      T16_2_monotone_deadline_tightening base c1 hd
    have hrest : effectiveDeadline base ((c1 ++ [hd]) ++ tl) ≤ effectiveDeadline base (c1 ++ [hd]) :=
      ih (c1 ++ [hd])
    rw [List.append_assoc] at hrest
    exact Nat.le_trans hrest hstep

theorem T16_2_deadline_bounds_every_link
    (base : Nat) (chain : List AdaptiveHandoffLink) :
    ∀ l ∈ chain, effectiveDeadline base chain ≤ linkDeadline l := by
  induction chain with
  | nil => intro l hl; cases hl
  | cons hd tl ih =>
    intro l hl
    simp only [effectiveDeadline]
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih l hmem)

theorem T16_2_deadline_le_base
    (base : Nat) (chain : List AdaptiveHandoffLink) :
    effectiveDeadline base chain ≤ base := by
  induction chain with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    simp only [effectiveDeadline]
    exact Nat.le_trans (Nat.min_le_right _ _) ih

theorem T16_2_deadline_iff_all_links
    (base targetEpoch : Nat) (chain : List AdaptiveHandoffLink)
    (hbase : targetEpoch ≤ base) :
    targetEpoch ≤ effectiveDeadline base chain ↔
      ∀ l ∈ chain, targetEpoch ≤ linkDeadline l := by
  induction chain with
  | nil =>
    simp [effectiveDeadline, hbase]
  | cons hd tl ih =>
    simp only [effectiveDeadline, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      refine ⟨Nat.le_trans h (Nat.min_le_left _ _), ?_⟩
      exact ih.mp (Nat.le_trans h (Nat.min_le_right _ _))
    · rintro ⟨hhd, htl⟩
      exact Nat.le_min.mpr ⟨hhd, ih.mpr htl⟩

theorem T16_2_total_churn_append
    (chain : List AdaptiveHandoffLink) (newLink : AdaptiveHandoffLink) :
    totalChurn (chain ++ [newLink]) = totalChurn chain + newLink.linkChurn := by
  induction chain with
  | nil => simp [totalChurn]
  | cons hd tl ih =>
    simp [totalChurn, ih, Nat.add_assoc]

theorem T16_2_total_churn_monotone
    (chain : List AdaptiveHandoffLink) (newLink : AdaptiveHandoffLink) :
    totalChurn chain ≤ totalChurn (chain ++ [newLink]) := by
  rw [T16_2_total_churn_append]
  exact Nat.le_add_right _ _

theorem T16_2_churn_extension_never_widens_deadline
    (base targetEpoch : Nat) (chain : List AdaptiveHandoffLink) (newLink : AdaptiveHandoffLink)
    (hexpired : targetEpoch > effectiveDeadline base chain) :
    targetEpoch > effectiveDeadline base (chain ++ [newLink]) := by
  have hmono := T16_2_monotone_deadline_tightening base chain newLink
  omega

theorem T16_2_extension_soundness_iff
    (pol : AdaptiveHorizonPolicy) (base : Nat)
    (chain : List AdaptiveHandoffLink) (newLink : AdaptiveHandoffLink)
    (hbase : newLink.link.toEpoch ≤ base) :
    chainAdaptiveOk pol newLink.link.toEpoch newLink.link.toEpoch (chain ++ [newLink]) = true ↔
      (pol.minUnbond > 0 ∧
       (∀ l ∈ chain, l.unbondingHorizon ≥ pol.minUnbond ∧ l.linkChurn ≤ pol.maxLinkChurn) ∧
       newLink.unbondingHorizon ≥ pol.minUnbond ∧
       newLink.linkChurn ≤ pol.maxLinkChurn ∧
       newLink.link.toEpoch ≤ effectiveDeadline base (chain ++ [newLink]) ∧
       totalChurn chain + newLink.linkChurn ≤ pol.maxTotalChurn) := by
  unfold chainAdaptiveOk
  rw [T16_2_total_churn_append, T16_2_deadline_iff_all_links base newLink.link.toEpoch (chain ++ [newLink]) hbase]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨⟨hmin, hall⟩, htot⟩
    refine ⟨hmin, ?_, ?_, ?_, ?_, htot⟩
    · intro l hl
      have hok := hall l (Or.inl hl)
      unfold linkAdaptiveOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨hok.1.1.1.2, hok.1.1.2⟩
    · have hok := hall newLink (Or.inr rfl)
      unfold linkAdaptiveOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.2
    · have hok := hall newLink (Or.inr rfl)
      unfold linkAdaptiveOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.2
    · intro l hl
      have hok := hall l hl
      unfold linkAdaptiveOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.2
  · rintro ⟨hmin, hchain, hnewU, hnewC, hdl, htot⟩
    refine ⟨⟨hmin, ?_⟩, htot⟩
    intro l hl
    have hdl_l := hdl l hl
    unfold linkAdaptiveOk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases hl with hmem | rfl
    · have ⟨hu, hc⟩ := hchain l hmem
      exact ⟨⟨⟨⟨hmin, hu⟩, hc⟩, hdl_l⟩, hdl_l⟩
    · exact ⟨⟨⟨⟨hmin, hnewU⟩, hnewC⟩, hdl_l⟩, hdl_l⟩

theorem T16_2_tighter_policy_monotone
    (pol1 pol2 : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink)
    (hmin1 : pol1.minUnbond > 0)
    (hmin : pol1.minUnbond ≤ pol2.minUnbond)
    (hlc : pol2.maxLinkChurn ≤ pol1.maxLinkChurn)
    (htc : pol2.maxTotalChurn ≤ pol1.maxTotalChurn)
    (h2 : chainAdaptiveOk pol2 targetEpoch currentEpoch chain = true) :
    chainAdaptiveOk pol1 targetEpoch currentEpoch chain = true := by
  unfold chainAdaptiveOk at h2 ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2 ⊢
  refine ⟨⟨hmin1, ?_⟩, by omega⟩
  intro l hl
  have hok := h2.1.2 l hl
  unfold linkAdaptiveOk at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  exact ⟨⟨⟨⟨hmin1, by omega⟩, by omega⟩, hok.1.2⟩, hok.2⟩

-- ============================================================================
-- T16.3: Cross-Verifier Adaptive Horizon Agreement & Fail-Closed Determinism
-- ============================================================================

theorem T16_3_cross_verifier_verdict_agreement
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chainA chainB : List AdaptiveHandoffLink)
    (hEq : chainA = chainB) :
    chainAdaptiveOk pol targetEpoch currentEpoch chainA =
      chainAdaptiveOk pol targetEpoch currentEpoch chainB := by
  subst hEq
  rfl

theorem T16_3_cross_verifier_code_agreement
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chainA chainB : List AdaptiveHandoffLink)
    (wsA wsB : Bool)
    (hEq : chainA = chainB) (hWs : wsA = wsB) :
    adaptiveChainCode pol targetEpoch currentEpoch chainA wsA =
      adaptiveChainCode pol targetEpoch currentEpoch chainB wsB := by
  subst hEq
  subst hWs
  rfl

theorem T16_3_cross_verifier_target_roster_agreement
    (inp : AdaptiveHorizonInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowAdaptiveHorizon inp nowTick deltaMax maxSkew expectedSeq
          viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    inp.ws.checkpointA.epoch = inp.ws.checkpointB.epoch ∧
    inp.ws.checkpointA.rosterDigest = inp.ws.checkpointB.rosterDigest ∧
    inp.ws.checkpointA.rosterSize = inp.ws.checkpointB.rosterSize ∧
    inp.ws.checkpointA.f = inp.ws.checkpointB.f ∧
    revokedDigest inp.ws.checkpointA.revoked = revokedDigest inp.ws.checkpointB.revoked ∧
    chainsConsistent inp.ws.chainA inp.ws.chainB = true ∧
    sampleMedian viewA = sampleMedian viewB := by
  have hws := (T16_1_allow_implies_ws_and_adaptive inp nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d h).2.2
  exact T15_2_cross_verifier_anchor_and_target_agreement inp.ws nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hws

theorem T16_3_fail_closed_unbonding_floor
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hbad : pol.minUnbond = 0 ∨ ∃ l ∈ chain, l.unbondingHorizon < pol.minUnbond) :
    chainAdaptiveOk pol targetEpoch currentEpoch chain = false ∧
    adaptiveChainCode pol targetEpoch currentEpoch chain wsAllowed = .unbondingFloorViolated := by
  constructor
  · unfold chainAdaptiveOk
    rcases hbad with h0 | ⟨l, hl, hlt⟩
    · simp [h0]
    · cases hok : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
      | false => simp
      | true =>
        have hlink := List.all_eq_true.mp hok l hl
        unfold linkAdaptiveOk at hlink
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlink
        omega
  · unfold adaptiveChainCode
    have hcond : (!(decide (pol.minUnbond > 0)) ||
        chain.any (fun l => decide (l.unbondingHorizon < pol.minUnbond))) = true := by
      rcases hbad with h0 | ⟨l, hl, hlt⟩
      · simp [h0]
      · simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨l, hl, hlt⟩
    simp [hcond]

theorem T16_3_fail_closed_link_churn
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hfloorOk : pol.minUnbond > 0 ∧ ∀ l ∈ chain, l.unbondingHorizon ≥ pol.minUnbond)
    (hbad : ∃ l ∈ chain, l.linkChurn > pol.maxLinkChurn) :
    chainAdaptiveOk pol targetEpoch currentEpoch chain = false ∧
    adaptiveChainCode pol targetEpoch currentEpoch chain wsAllowed = .linkChurnLimitExceeded := by
  rcases hbad with ⟨l, hl, hgt⟩
  constructor
  · unfold chainAdaptiveOk
    cases hok : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
    | false => simp
    | true =>
      have hlink := List.all_eq_true.mp hok l hl
      unfold linkAdaptiveOk at hlink
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlink
      omega
  · unfold adaptiveChainCode
    have hf1 : (!(decide (pol.minUnbond > 0)) ||
        chain.any (fun x => decide (x.unbondingHorizon < pol.minUnbond))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.any_eq_false]
      refine ⟨hfloorOk.1, ?_⟩
      intro x hx
      have := hfloorOk.2 x hx
      omega
    have hf2 : chain.any (fun x => decide (x.linkChurn > pol.maxLinkChurn)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨l, hl, hgt⟩
    simp [hf1, hf2]

theorem T16_3_fail_closed_cumulative_churn
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hfloorOk : pol.minUnbond > 0 ∧ ∀ l ∈ chain, l.unbondingHorizon ≥ pol.minUnbond)
    (hlinkOk : ∀ l ∈ chain, l.linkChurn ≤ pol.maxLinkChurn)
    (hbad : totalChurn chain > pol.maxTotalChurn) :
    chainAdaptiveOk pol targetEpoch currentEpoch chain = false ∧
    adaptiveChainCode pol targetEpoch currentEpoch chain wsAllowed = .cumulativeChurnBudgetExceeded := by
  constructor
  · unfold chainAdaptiveOk
    have hfalse : decide (totalChurn chain ≤ pol.maxTotalChurn) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp [hfalse]
  · unfold adaptiveChainCode
    have hf1 : (!(decide (pol.minUnbond > 0)) ||
        chain.any (fun x => decide (x.unbondingHorizon < pol.minUnbond))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.any_eq_false]
      refine ⟨hfloorOk.1, ?_⟩
      intro x hx; have := hfloorOk.2 x hx; omega
    have hf2 : chain.any (fun x => decide (x.linkChurn > pol.maxLinkChurn)) = false := by
      simp only [List.any_eq_false]
      intro x hx; have := hlinkOk x hx; intro hcontra; have := of_decide_eq_true hcontra; omega
    have hf3 : decide (totalChurn chain > pol.maxTotalChurn) = true := by
      simp only [decide_eq_true_eq]; exact hbad
    simp [hf1, hf2, hf3]

theorem T16_3_fail_closed_mid_chain_shrinkage
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hfloorOk : pol.minUnbond > 0 ∧ ∀ l ∈ chain, l.unbondingHorizon ≥ pol.minUnbond)
    (hlinkOk : ∀ l ∈ chain, l.linkChurn ≤ pol.maxLinkChurn)
    (htotOk : totalChurn chain ≤ pol.maxTotalChurn)
    (hbad : ∃ l ∈ chain, targetEpoch > linkDeadline l) :
    chainAdaptiveOk pol targetEpoch currentEpoch chain = false ∧
    adaptiveChainCode pol targetEpoch currentEpoch chain wsAllowed = .adaptiveHorizonExceeded := by
  rcases hbad with ⟨l, hl, hgt⟩
  constructor
  · unfold chainAdaptiveOk
    cases hok : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
    | false => simp
    | true =>
      have hlink := List.all_eq_true.mp hok l hl
      unfold linkAdaptiveOk at hlink
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlink
      omega
  · unfold adaptiveChainCode
    have hf1 : (!(decide (pol.minUnbond > 0)) ||
        chain.any (fun x => decide (x.unbondingHorizon < pol.minUnbond))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.any_eq_false]
      refine ⟨hfloorOk.1, ?_⟩
      intro x hx; have := hfloorOk.2 x hx; omega
    have hf2 : chain.any (fun x => decide (x.linkChurn > pol.maxLinkChurn)) = false := by
      simp only [List.any_eq_false]
      intro x hx; have := hlinkOk x hx; intro hcontra; have := of_decide_eq_true hcontra; omega
    have hf3 : decide (totalChurn chain > pol.maxTotalChurn) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have hf4 : chain.any (fun x => decide (targetEpoch > linkDeadline x)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨l, hl, hgt⟩
    simp [hf1, hf2, hf3, hf4]

theorem T16_3_fail_closed_deadline_expired
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) (wsAllowed : Bool)
    (hfloorOk : pol.minUnbond > 0 ∧ ∀ l ∈ chain, l.unbondingHorizon ≥ pol.minUnbond)
    (hlinkOk : ∀ l ∈ chain, l.linkChurn ≤ pol.maxLinkChurn)
    (htotOk : totalChurn chain ≤ pol.maxTotalChurn)
    (htargetOk : ∀ l ∈ chain, targetEpoch ≤ linkDeadline l)
    (hbad : ∃ l ∈ chain, currentEpoch > linkDeadline l) :
    chainAdaptiveOk pol targetEpoch currentEpoch chain = false ∧
    adaptiveChainCode pol targetEpoch currentEpoch chain wsAllowed = .chainDeadlineExpired := by
  rcases hbad with ⟨l, hl, hgt⟩
  constructor
  · unfold chainAdaptiveOk
    cases hok : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
    | false => simp
    | true =>
      have hlink := List.all_eq_true.mp hok l hl
      unfold linkAdaptiveOk at hlink
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlink
      omega
  · unfold adaptiveChainCode
    have hf1 : (!(decide (pol.minUnbond > 0)) ||
        chain.any (fun x => decide (x.unbondingHorizon < pol.minUnbond))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.any_eq_false]
      refine ⟨hfloorOk.1, ?_⟩
      intro x hx; have := hfloorOk.2 x hx; omega
    have hf2 : chain.any (fun x => decide (x.linkChurn > pol.maxLinkChurn)) = false := by
      simp only [List.any_eq_false]
      intro x hx; have := hlinkOk x hx; intro hcontra; have := of_decide_eq_true hcontra; omega
    have hf3 : decide (totalChurn chain > pol.maxTotalChurn) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have hf4 : chain.any (fun x => decide (targetEpoch > linkDeadline x)) = false := by
      simp only [List.any_eq_false]
      intro x hx; have := htargetOk x hx; intro hcontra; have := of_decide_eq_true hcontra; omega
    have hf5 : chain.any (fun x => decide (currentEpoch > linkDeadline x)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨l, hl, hgt⟩
    simp [hf1, hf2, hf3, hf4, hf5]

theorem T16_3_code_ok_iff_allowed
    (pol : AdaptiveHorizonPolicy) (targetEpoch currentEpoch : Nat)
    (chain : List AdaptiveHandoffLink) (wsAllowed : Bool) :
    adaptiveChainCode pol targetEpoch currentEpoch chain wsAllowed = .ok ↔
      (chainAdaptiveOk pol targetEpoch currentEpoch chain = true ∧ wsAllowed = true) := by
  unfold adaptiveChainCode chainAdaptiveOk
  cases h1 : decide (pol.minUnbond > 0) with
  | false => simp
  | true =>
    have hminPos : pol.minUnbond > 0 := of_decide_eq_true h1
    cases h2 : chain.any (fun l => decide (l.unbondingHorizon < pol.minUnbond)) with
    | true =>
      obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp h2
      have hlt' : l.unbondingHorizon < pol.minUnbond := of_decide_eq_true hlt
      have hall : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) = false := by
        cases hc : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
        | false => rfl
        | true =>
          have hlk := List.all_eq_true.mp hc l hl
          unfold linkAdaptiveOk at hlk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlk
          omega
      simp [hall]
    | false =>
      have h2' : ∀ l ∈ chain, l.unbondingHorizon ≥ pol.minUnbond := by
        intro l hl
        have hn := List.any_eq_false.mp h2 l hl
        simp only [decide_eq_true_eq] at hn
        omega
      cases h3 : chain.any (fun l => decide (l.linkChurn > pol.maxLinkChurn)) with
      | true =>
        obtain ⟨l, hl, hgt⟩ := List.any_eq_true.mp h3
        have hgt' : l.linkChurn > pol.maxLinkChurn := of_decide_eq_true hgt
        have hall : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) = false := by
          cases hc : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
          | false => rfl
          | true =>
            have hlk := List.all_eq_true.mp hc l hl
            unfold linkAdaptiveOk at hlk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlk
            omega
        simp [hall]
      | false =>
        have h3' : ∀ l ∈ chain, l.linkChurn ≤ pol.maxLinkChurn := by
          intro l hl
          have hn := List.any_eq_false.mp h3 l hl
          simp only [decide_eq_true_eq] at hn
          omega
        cases h4 : decide (totalChurn chain > pol.maxTotalChurn) with
        | true =>
          have h4' : totalChurn chain > pol.maxTotalChurn := of_decide_eq_true h4
          have hle4 : decide (totalChurn chain ≤ pol.maxTotalChurn) = false := by
            simp only [decide_eq_false_iff_not]; omega
          simp [hle4]
        | false =>
          have h4' : ¬ (totalChurn chain > pol.maxTotalChurn) := of_decide_eq_false h4
          have hle4 : decide (totalChurn chain ≤ pol.maxTotalChurn) = true := by
            simp only [decide_eq_true_eq]; omega
          cases h5 : chain.any (fun l => decide (targetEpoch > linkDeadline l)) with
          | true =>
            obtain ⟨l, hl, hgt⟩ := List.any_eq_true.mp h5
            have hgt' : targetEpoch > linkDeadline l := of_decide_eq_true hgt
            have hall : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) = false := by
              cases hc : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
              | false => rfl
              | true =>
                have hlk := List.all_eq_true.mp hc l hl
                unfold linkAdaptiveOk at hlk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hlk
                omega
            simp [hall]
          | false =>
            have h5' : ∀ l ∈ chain, targetEpoch ≤ linkDeadline l := by
              intro l hl
              have hn := List.any_eq_false.mp h5 l hl
              simp only [decide_eq_true_eq] at hn
              omega
            cases h6 : chain.any (fun l => decide (currentEpoch > linkDeadline l)) with
            | true =>
              obtain ⟨l, hl, hgt⟩ := List.any_eq_true.mp h6
              have hgt' : currentEpoch > linkDeadline l := of_decide_eq_true hgt
              have hall : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) = false := by
                cases hc : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) with
                | false => rfl
                | true =>
                  have hlk := List.all_eq_true.mp hc l hl
                  unfold linkAdaptiveOk at hlk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlk
                  omega
              simp [hall]
            | false =>
              have h6' : ∀ l ∈ chain, currentEpoch ≤ linkDeadline l := by
                intro l hl
                have hn := List.any_eq_false.mp h6 l hl
                simp only [decide_eq_true_eq] at hn
                omega
              have hall : chain.all (linkAdaptiveOk pol targetEpoch currentEpoch) = true := by
                simp only [List.all_eq_true]
                intro x hx
                unfold linkAdaptiveOk
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨⟨⟨hminPos, h2' x hx⟩, h3' x hx⟩, h5' x hx⟩, h6' x hx⟩
              cases wsAllowed <;> simp [hall, hle4]

theorem T16_3_end_to_end_noninterference
    (inp : AdaptiveHorizonInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (h : allowAdaptiveHorizon inp nowTick deltaMax maxSkew expectedSeq
          viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    (∀ l ∈ inp.adaptiveChainA, ¬ linkPosteriorCorruptible inp.ws.targetEpoch l) ∧
    ¬ retiredKeyCorruptible inp.ws.currentEpoch inp.ws.checkpointA.epoch inp.ws.unbondingHorizon ∧
    (∀ e ∈ d, entryAllowed (effectiveEclipseView localView wm hb) clr e = true) ∧
    (∀ x, (x ∈ inp.ws.checkpointA.revoked ∨ ∃ l ∈ inp.ws.chainA, x ∈ l.linkRevoked) → x ∉ inp.ws.targetRoster) ∧
    sampleMedian viewA = sampleMedian viewB ∧
    hasEquivocation (viewA ++ viewB ++ echo) = false ∧
    skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax = true := by
  have hall := T16_1_allow_implies_ws_and_adaptive inp nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d h
  exact ⟨T16_1_mid_chain_posterior_corruption_impossible inp.policy inp.ws.targetEpoch inp.ws.currentEpoch
    inp.adaptiveChainA hall.1, T15_3_weak_subjectivity_noninterference inp.ws nowTick deltaMax maxSkew expectedSeq
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hall.2.2⟩


-- ============================================================================
-- Constructive Witnesses (T16.1 Static-Horizon Counterexample & T16.3 Liveness)
-- ============================================================================

private def ahLink
    (eFrom eTo : Nat) (rFrom rTo : Roster) (revFrom revAdded : List SignerId)
    (unbond churn : Nat) : AdaptiveHandoffLink :=
  { link :=
      { fromEpoch := eFrom
        toEpoch := eTo
        fromRosterDigest := rosterDigest rFrom
        toRosterDigest := rosterDigest rTo
        fromRosterSize := rFrom.length
        toRosterSize := rTo.length
        fOld := 1
        fNew := 1
        oldEndorserCount := 3
        newEndorserCount := 3
        oldAggSigValid := true
        newAggSigValid := true
        linkRevoked := revAdded
        linkRevocationJustified := true
        fromRevokedDigest := revokedDigest revFrom
        toRevokedDigest := revokedDigest (mergeRevoked revFrom revAdded)
        revokedSignerIncluded := false
        equivocatingLink := false }
    unbondingHorizon := unbond
    linkChurn := churn }

private def ahTargetSamples : List SignedSample :=
  [ ⟨1, 20, 6, 95, true⟩, ⟨5, 20, 6, 96, true⟩,
    ⟨6, 20, 6, 97, true⟩, ⟨7, 20, 6, 96, true⟩ ]

private def ahAnchorClean : CheckpointAnchor :=
  { epoch := 3
    rosterDigest := rosterDigest [1, 2, 3, 4]
    rosterSize := 4
    f := 1
    revoked := []
    sourceTrusted := true
    invalidated := false }

/-- Mid-chain unbonding shrinkage counterexample:
    Static initial-epoch horizon u_0 = 6 accepts (6 - 3 = 3 <= 6),
    but link 1 (fromEpoch = 4) shrinks unbonding to u_1 = 1 < 6 - 4 = 2,
    so posterior corruption succeeds at link 1. AC-15 accepts; AC-16 rejects! -/
private def ahShrinkChain : List AdaptiveHandoffLink :=
  [ ahLink 3 4 [1, 2, 3, 4] [1, 2, 3, 5] [] [4] 6 25,
    ahLink 4 5 [1, 2, 3, 5] [1, 2, 5, 6] [4] [3] 1 25,
    ahLink 5 6 [1, 2, 5, 6] [1, 5, 6, 7] [3, 4] [] 6 0 ]

private def ahShrinkInput : AdaptiveHorizonInput :=
  { ws :=
      { currentEpoch := 6
        maxCheckpointAge := 6
        unbondingHorizon := 6
        checkpointA := ahAnchorClean
        checkpointB := ahAnchorClean
        targetEpoch := 6
        targetRoster := [1, 5, 6, 7]
        targetF := 1
        chainA := ahShrinkChain.map (·.link)
        chainB := ahShrinkChain.map (·.link) }
    policy := { minUnbond := 1, maxLinkChurn := 35, maxTotalChurn := 80 }
    adaptiveChainA := ahShrinkChain
    adaptiveChainB := ahShrinkChain }

/-- Clean heterogeneous-churn, variable-unbonding chain where every link remains
    slashable at targetEpoch = 6 (deadlines 9, 7, 9 >= 6) and churn 50 <= 80. -/
private def ahCleanChain : List AdaptiveHandoffLink :=
  [ ahLink 3 4 [1, 2, 3, 4] [1, 2, 3, 5] [] [4] 6 25,
    ahLink 4 5 [1, 2, 3, 5] [1, 2, 5, 6] [4] [3] 3 25,
    ahLink 5 6 [1, 2, 5, 6] [1, 5, 6, 7] [3, 4] [] 4 0 ]

private def ahCleanInput : AdaptiveHorizonInput :=
  { ws :=
      { currentEpoch := 6
        maxCheckpointAge := 6
        unbondingHorizon := 6
        checkpointA := ahAnchorClean
        checkpointB := ahAnchorClean
        targetEpoch := 6
        targetRoster := [1, 5, 6, 7]
        targetF := 1
        chainA := ahCleanChain.map (·.link)
        chainB := ahCleanChain.map (·.link) }
    policy := { minUnbond := 2, maxLinkChurn := 35, maxTotalChurn := 80 }
    adaptiveChainA := ahCleanChain
    adaptiveChainB := ahCleanChain }

theorem T16_1_static_horizon_counterexample_witness :
    (∃ l ∈ ahShrinkChain, linkPosteriorCorruptible ahShrinkInput.ws.targetEpoch l) ∧
    allowWeakSubjectivity ahShrinkInput.ws 100 5 5 20
      ahTargetSamples ahTargetSamples [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = true ∧
    allowAdaptiveHorizon ahShrinkInput 100 5 5 20
      ahTargetSamples ahTargetSamples [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = false := by
  refine ⟨⟨ahLink 4 5 [1, 2, 3, 5] [1, 2, 5, 6] [4] [3] 1 25,
      by simp [ahShrinkChain],
      by unfold linkPosteriorCorruptible ahShrinkInput ahLink; decide⟩,
    by decide, by decide⟩

theorem T16_3_clean_adaptive_liveness_witness :
    effectiveDeadline 9 ahCleanChain = 7 ∧
    totalChurn ahCleanChain = 50 ∧
    allowAdaptiveHorizon ahCleanInput 100 5 5 20
      ahTargetSamples ahTargetSamples.reverse [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = true := by
  decide

end AC.AdaptiveHorizon
