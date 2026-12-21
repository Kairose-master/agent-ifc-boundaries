/-
  AC.ChainedHandoffLightClient — Multi-Epoch Chained Handoff Compression &
  Light-Client Verification of Reconfigurable Quorum Clocks (H-40, AC-14).

  Extends AC.ReconfigurableQuorumClock (H-39, AC-13) from single-step e -> e+1
  reconfiguration to compressed multi-epoch chained handoff proofs
  e_0 -> e_1 -> ... -> e_k verified by a light client anchored at a trusted
  epoch-e_0 roster digest in O(k) link checks instead of O(k * n) raw signature
  replay.

  Theorems:
    T14.1 — Multi-Epoch Chained Handoff Inductive Soundness & Anchor-to-Target
            Forgery Impossibility.
    T14.2 — Light-Client Cross-Verifier Target-Roster & Quorum-Median Agreement
            + Compositional Compressed Verification Equivalence.
    T14.3 — Light-Client End-to-End Noninterference, Fail-Closed Monotonicity,
            Clean Multi-Hop Completeness & Partition Locality.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.ReconfigurableQuorumClock

namespace AC.ChainedHandoffLightClient

open AC
open AC.FederatedEpoch
open AC.GossipEclipse
open AC.ClockSkewLease
open AC.ByzantineQuorumClock
open AC.EquivocationQuorumClock
open AC.ReconfigurableQuorumClock

abbrev RosterDigest := List SignerId

def dedupRoster : List SignerId → List SignerId
  | [] => []
  | x :: xs =>
      let rest := dedupRoster xs
      if rest.contains x then rest else x :: rest

def mergeRevoked (acc added : List SignerId) : List SignerId :=
  canonicalRoster (dedupRoster (acc ++ added))

def rosterDigest (r : Roster) : RosterDigest :=
  canonicalRoster r

def revokedDigest (r : List SignerId) : RosterDigest :=
  canonicalRoster (dedupRoster r)

structure HandoffLink where
  fromEpoch               : Nat
  toEpoch                 : Nat
  fromRosterDigest        : RosterDigest
  toRosterDigest          : RosterDigest
  fromRosterSize          : Nat
  toRosterSize            : Nat
  fOld                    : Nat
  fNew                    : Nat
  oldEndorserCount        : Nat
  newEndorserCount        : Nat
  oldAggSigValid          : Bool
  newAggSigValid          : Bool
  linkRevoked             : List SignerId
  linkRevocationJustified : Bool
  fromRevokedDigest       : RosterDigest
  toRevokedDigest         : RosterDigest
  revokedSignerIncluded   : Bool
  equivocatingLink        : Bool
deriving DecidableEq, Repr

structure ChainState where
  epoch      : Nat
  digest     : RosterDigest
  size       : Nat
  f          : Nat
  accRevoked : List SignerId
deriving DecidableEq, Repr

structure LightClientInput where
  anchorEpoch        : Nat
  anchorRosterDigest : RosterDigest
  anchorRosterSize   : Nat
  anchorF            : Nat
  anchorRevoked      : List SignerId
  targetEpoch        : Nat
  targetRoster       : Roster
  targetF            : Nat
  chainA             : List HandoffLink
  chainB             : List HandoffLink
deriving Repr

def linkQuorumValid (count size f : Nat) : Bool :=
  strictMajority count size && decide (count ≥ 2 * f + 1) && decide (count ≤ size)

def anchorWellFormed (size f : Nat) (initRev : List SignerId) : Bool :=
  decide (size ≥ 3 * f + 1) && nodupRoster initRev

def initChainState (ep : Nat) (dig : RosterDigest) (size f : Nat) (initRev : List SignerId) : ChainState :=
  { epoch := ep, digest := dig, size := size, f := f, accRevoked := canonicalRoster (dedupRoster initRev) }

def nextChainState (st : ChainState) (l : HandoffLink) : ChainState :=
  { epoch := l.toEpoch
    digest := l.toRosterDigest
    size := l.toRosterSize
    f := l.fNew
    accRevoked := mergeRevoked st.accRevoked l.linkRevoked }

def linkStepValid (st : ChainState) (l : HandoffLink) : Bool :=
  decide (l.fromEpoch = st.epoch) &&
  decide (l.fromRosterDigest = st.digest) &&
  decide (l.fromRosterSize = st.size) &&
  decide (l.fOld = st.f) &&
  decide (l.toEpoch = st.epoch + 1) &&
  decide (l.fromRosterSize ≥ 3 * l.fOld + 1) &&
  decide (l.toRosterSize ≥ 3 * l.fNew + 1) &&
  nodupRoster l.linkRevoked &&
  !l.equivocatingLink &&
  l.oldAggSigValid &&
  l.newAggSigValid &&
  linkQuorumValid l.oldEndorserCount l.fromRosterSize l.fOld &&
  linkQuorumValid l.newEndorserCount l.toRosterSize l.fNew &&
  (l.linkRevoked.isEmpty || l.linkRevocationJustified) &&
  decide (l.fromRevokedDigest = revokedDigest st.accRevoked) &&
  decide (l.toRevokedDigest = revokedDigest (mergeRevoked st.accRevoked l.linkRevoked)) &&
  !l.revokedSignerIncluded

def chainStepsValid : ChainState → List HandoffLink → Bool
  | _, [] => true
  | st, l :: rest => linkStepValid st l && chainStepsValid (nextChainState st l) rest

def finalChainState : ChainState → List HandoffLink → ChainState
  | st, [] => st
  | st, l :: rest => finalChainState (nextChainState st l) rest

def chainLinkChecks : List HandoffLink → Nat
  | [] => 0
  | _ :: rest => 1 + chainLinkChecks rest

def chainValid (anchorEpoch : Nat) (anchorDigest : RosterDigest) (anchorSize anchorF : Nat)
    (anchorRevoked : List SignerId) (targetEpoch : Nat) (targetRoster : Roster) (targetF : Nat)
    (chain : List HandoffLink) : Bool :=
  let st0 := initChainState anchorEpoch anchorDigest anchorSize anchorF anchorRevoked
  let stF := finalChainState st0 chain
  !chain.isEmpty &&
  anchorWellFormed anchorSize anchorF anchorRevoked &&
  chainStepsValid st0 chain &&
  decide (stF.epoch = targetEpoch) &&
  nodupRoster targetRoster &&
  decide (targetRoster.length = stF.size) &&
  decide (rosterDigest targetRoster = stF.digest) &&
  decide (targetF = stF.f) &&
  disjointFrom stF.accRevoked targetRoster

abbrev LinkTuple :=
  Nat × Nat × RosterDigest × RosterDigest × Nat × Nat × Nat × Nat × RosterDigest × RosterDigest × Roster

def linkTuple (l : HandoffLink) : LinkTuple :=
  (l.fromEpoch, l.toEpoch, l.fromRosterDigest, l.toRosterDigest,
   l.fromRosterSize, l.toRosterSize, l.fOld, l.fNew,
   l.fromRevokedDigest, l.toRevokedDigest, canonicalRoster l.linkRevoked)

def linkConsistent (a b : HandoffLink) : Bool :=
  linkTuple a == linkTuple b

def chainsConsistent : List HandoffLink → List HandoffLink → Bool
  | [], [] => true
  | a :: as, b :: bs => linkConsistent a b && chainsConsistent as bs
  | _, _ => false

/-- Naive light-client baseline (T14.1): trusts a chain if it is non-empty and
    its last link claims a valid aggregated new-quorum signature with >= 1 endorser. -/
def naiveLightClientAccepted (chain : List HandoffLink) : Bool :=
  match chain.getLast? with
  | none => false
  | some last => last.newAggSigValid && decide (last.newEndorserCount ≥ 1)

def allowChainedHandoffLightClient
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) : Bool :=
  let st0 := initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
  let stF := finalChainState st0 inp.chainA
  chainValid inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
    inp.targetEpoch inp.targetRoster inp.targetF inp.chainA &&
  chainValid inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
    inp.targetEpoch inp.targetRoster inp.targetF inp.chainB &&
  chainsConsistent inp.chainA inp.chainB &&
  allActiveMembers viewA inp.targetRoster stF.accRevoked &&
  allActiveMembers viewB inp.targetRoster stF.accRevoked &&
  allBoundToEpoch viewA inp.targetEpoch &&
  allBoundToEpoch viewB inp.targetEpoch &&
  allowEquivQuorumClock nowTick deltaMax maxSkew inp.targetF expectedSeq inp.targetEpoch
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d

/-! ### Supporting Digest, Sorting & Revocation Lemmas -/

theorem mem_dedupRoster_iff : ∀ (xs : List SignerId) (x : SignerId),
    x ∈ dedupRoster xs ↔ x ∈ xs
  | [], _ => by simp [dedupRoster]
  | y :: ys, x => by
      simp only [dedupRoster]
      by_cases hc : (dedupRoster ys).contains y
      · simp only [hc, ite_true, List.mem_cons]
        rw [mem_dedupRoster_iff ys x]
        have hy : y ∈ dedupRoster ys := List.contains_iff_mem.mp hc
        have hy' : y ∈ ys := (mem_dedupRoster_iff ys y).mp hy
        constructor
        · intro hx; exact Or.inr hx
        · intro hx; cases hx with
          | inl hxy => subst hxy; exact hy'
          | inr hys => exact hys
      · simp only [hc, Bool.false_eq_true, ite_false, List.mem_cons]
        rw [mem_dedupRoster_iff ys x]

theorem dedupRoster_nodup : ∀ xs : List SignerId, (dedupRoster xs).Nodup
  | [] => by simp [dedupRoster]
  | y :: ys => by
      simp only [dedupRoster]
      have ih := dedupRoster_nodup ys
      by_cases hc : (dedupRoster ys).contains y
      · simp only [hc, ite_true]; exact ih
      · simp only [hc, Bool.false_eq_true, ite_false, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hmemy
        exact hc (List.contains_iff_mem.mpr hmemy)

theorem mem_canonicalRoster_iff (x : SignerId) (xs : List SignerId) :
    x ∈ canonicalRoster xs ↔ x ∈ xs :=
  (canonicalRoster_perm xs).mem_iff

theorem mem_mergeRevoked_iff (x : SignerId) (acc added : List SignerId) :
    x ∈ mergeRevoked acc added ↔ x ∈ acc ∨ x ∈ added := by
  simp [mergeRevoked, mem_canonicalRoster_iff, mem_dedupRoster_iff, List.mem_append]

theorem rosterDigest_eq_iff (a b : Roster) :
    rosterDigest a = rosterDigest b ↔ rosterEq a b = true := by
  simp [rosterDigest, rosterEq]

private theorem sorted_nat_eq_of_perm : ∀ {l1 l2 : List Nat},
    l1.Perm l2 → l1.Pairwise (· ≤ ·) → l2.Pairwise (· ≤ ·) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: as, b :: bs, hp, h1, h2 => by
      have ha_mem : a ∈ b :: bs := hp.mem_iff.mp (List.mem_cons_self ..)
      have hb_mem : b ∈ a :: as := hp.symm.mem_iff.mp (List.mem_cons_self ..)
      have hab : a ≤ b := by
        cases List.mem_cons.mp hb_mem with
        | inl h => omega
        | inr h => exact (List.pairwise_cons.mp h1).1 b h
      have hba : b ≤ a := by
        cases List.mem_cons.mp ha_mem with
        | inl h => omega
        | inr h => exact (List.pairwise_cons.mp h2).1 a h
      have heq : a = b := Nat.le_antisymm hab hba
      subst heq
      have hpt : as.Perm bs := hp.cons_inv
      have ht := sorted_nat_eq_of_perm hpt (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      rw [ht]

/-! ### T14.1 — Multi-Epoch Chained Handoff Inductive Soundness & Forgery Impossibility -/

theorem T14_1_chain_epoch_exact : ∀ (links : List HandoffLink) (st : ChainState),
    chainStepsValid st links = true →
    (finalChainState st links).epoch = st.epoch + links.length := by
  intro links
  induction links with
  | nil =>
      intro st _
      simp [finalChainState]
  | cons l rest ih =>
      intro st h
      simp only [chainStepsValid, Bool.and_eq_true] at h
      have hstep := h.1
      have hrest := h.2
      have hto : l.toEpoch = st.epoch + 1 := by
        simp only [linkStepValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
        exact hstep.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hih := ih (nextChainState st l) hrest
      simp only [finalChainState, nextChainState, List.length_cons] at hih ⊢
      omega

theorem T14_1_chain_revoked_monotone (x : SignerId) : ∀ (links : List HandoffLink) (st : ChainState),
    x ∈ st.accRevoked →
    x ∈ (finalChainState st links).accRevoked := by
  intro links
  induction links with
  | nil =>
      intro st hx; exact hx
  | cons l rest ih =>
      intro st hx
      apply ih (nextChainState st l)
      simp only [nextChainState, mem_mergeRevoked_iff]
      exact Or.inl hx

theorem T14_1_chain_revoked_link_persists (x : SignerId) : ∀ (links : List HandoffLink) (st : ChainState),
    (∃ l ∈ links, x ∈ l.linkRevoked) →
    x ∈ (finalChainState st links).accRevoked := by
  intro links
  induction links with
  | nil =>
      intro _ ⟨_, hl, _⟩
      cases hl
  | cons l rest ih =>
      intro st ⟨l', hl', hx⟩
      simp only [List.mem_cons] at hl'
      cases hl' with
      | inl heq =>
          rw [heq] at hx
          apply T14_1_chain_revoked_monotone x rest (nextChainState st l)
          simp only [nextChainState, mem_mergeRevoked_iff]
          exact Or.inr hx
      | inr hmem =>
          exact ih (nextChainState st l) ⟨l', hmem, hx⟩

theorem T14_1_empty_chain_rejected
    (ep : Nat) (dig : RosterDigest) (sz f : Nat) (rev : List SignerId)
    (tEp : Nat) (tRos : Roster) (tF : Nat) :
    chainValid ep dig sz f rev tEp tRos tF [] = false := by
  simp [chainValid]

theorem T14_1_anchor_mismatch_rejected
    (ep : Nat) (dig : RosterDigest) (sz f : Nat) (rev : List SignerId)
    (tEp : Nat) (tRos : Roster) (tF : Nat) (l : HandoffLink) (rest : List HandoffLink)
    (hmis : l.fromEpoch ≠ ep ∨ l.fromRosterDigest ≠ dig ∨ l.fromRosterSize ≠ sz ∨ l.fOld ≠ f) :
    chainValid ep dig sz f rev tEp tRos tF (l :: rest) = false := by
  unfold chainValid
  have hstep : linkStepValid (initChainState ep dig sz f rev) l = false := by
    unfold linkStepValid initChainState
    rcases hmis with h1 | h2 | h3 | h4
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]
  simp [chainStepsValid, hstep]

theorem T14_1_non_contiguous_epoch_rejected (st : ChainState) (l : HandoffLink) (rest : List HandoffLink)
    (hskip : l.toEpoch ≠ st.epoch + 1) :
    chainStepsValid st (l :: rest) = false := by
  simp [chainStepsValid, linkStepValid, hskip]

theorem T14_1_broken_digest_link_rejected (st : ChainState) (l1 l2 : HandoffLink) (rest : List HandoffLink)
    (hbrk : l2.fromRosterDigest ≠ l1.toRosterDigest) :
    chainStepsValid st (l1 :: l2 :: rest) = false := by
  simp [chainStepsValid, linkStepValid, nextChainState, hbrk]

theorem T14_1_under_quorum_old_rejected (st : ChainState) (l : HandoffLink) (rest : List HandoffLink)
    (hu : linkQuorumValid l.oldEndorserCount l.fromRosterSize l.fOld = false) :
    chainStepsValid st (l :: rest) = false := by
  simp [chainStepsValid, linkStepValid, hu]

theorem T14_1_under_quorum_new_rejected (st : ChainState) (l : HandoffLink) (rest : List HandoffLink)
    (hu : linkQuorumValid l.newEndorserCount l.toRosterSize l.fNew = false) :
    chainStepsValid st (l :: rest) = false := by
  simp [chainStepsValid, linkStepValid, hu]

theorem T14_1_invalid_agg_sig_rejected (st : ChainState) (l : HandoffLink) (rest : List HandoffLink)
    (hsig : l.oldAggSigValid = false ∨ l.newAggSigValid = false) :
    chainStepsValid st (l :: rest) = false := by
  rcases hsig with h | h <;> simp [chainStepsValid, linkStepValid, h]

theorem T14_1_revoked_signer_in_link_rejected (st : ChainState) (l : HandoffLink) (rest : List HandoffLink)
    (hr : l.revokedSignerIncluded = true) :
    chainStepsValid st (l :: rest) = false := by
  simp [chainStepsValid, linkStepValid, hr]

theorem T14_1_equivocating_link_rejected (st : ChainState) (l : HandoffLink) (rest : List HandoffLink)
    (heq : l.equivocatingLink = true) :
    chainStepsValid st (l :: rest) = false := by
  simp [chainStepsValid, linkStepValid, heq]

theorem T14_1_revoked_signer_resurrection_impossible
    (ep : Nat) (dig : RosterDigest) (sz f : Nat) (rev : List SignerId)
    (tEp : Nat) (tRos : Roster) (tF : Nat) (chain : List HandoffLink)
    (hvalid : chainValid ep dig sz f rev tEp tRos tF chain = true)
    (x : SignerId)
    (hx : x ∈ rev ∨ ∃ l ∈ chain, x ∈ l.linkRevoked) :
    x ∉ tRos := by
  unfold chainValid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  have hdisj : disjointFrom (finalChainState (initChainState ep dig sz f rev) chain).accRevoked tRos = true :=
    hvalid.2
  have hxFinal : x ∈ (finalChainState (initChainState ep dig sz f rev) chain).accRevoked := by
    cases hx with
    | inl hrev =>
        apply T14_1_chain_revoked_monotone x chain (initChainState ep dig sz f rev)
        simp only [initChainState, mem_canonicalRoster_iff, mem_dedupRoster_iff]
        exact hrev
    | inr hlink =>
        exact T14_1_chain_revoked_link_persists x chain (initChainState ep dig sz f rev) hlink
  intro hmem
  have h1 := List.all_eq_true.mp hdisj x hxFinal
  simp [hmem] at h1

theorem T14_1_target_roster_digest_mismatch_rejected
    (ep : Nat) (dig : RosterDigest) (sz f : Nat) (rev : List SignerId)
    (tEp : Nat) (tRos : Roster) (tF : Nat) (chain : List HandoffLink)
    (hmis : rosterDigest tRos ≠ (finalChainState (initChainState ep dig sz f rev) chain).digest) :
    chainValid ep dig sz f rev tEp tRos tF chain = false := by
  unfold chainValid
  simp [hmis]

/-! ### T14.2 — Cross-Verifier Target-Roster & Quorum-Median Agreement + Compression Equivalence -/

theorem T14_2_linkConsistent_refl (l : HandoffLink) : linkConsistent l l = true := by
  simp [linkConsistent]

theorem T14_2_chainsConsistent_refl : ∀ c : List HandoffLink, chainsConsistent c c = true
  | [] => rfl
  | l :: rest => by simp [chainsConsistent, T14_2_linkConsistent_refl, T14_2_chainsConsistent_refl rest]

theorem T14_2_chainsConsistent_symm : ∀ (c1 c2 : List HandoffLink),
    chainsConsistent c1 c2 = true → chainsConsistent c2 c1 = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [chainsConsistent, Bool.and_eq_true] at h ⊢
      have h1 : linkTuple a = linkTuple b := beq_iff_eq.mp h.1
      exact ⟨beq_iff_eq.mpr h1.symm, T14_2_chainsConsistent_symm as bs h.2⟩
  | [], _ :: _, h => by simp [chainsConsistent] at h
  | _ :: _, [], h => by simp [chainsConsistent] at h

theorem T14_2_chainsConsistent_trans : ∀ (c1 c2 c3 : List HandoffLink),
    chainsConsistent c1 c2 = true → chainsConsistent c2 c3 = true → chainsConsistent c1 c3 = true
  | [], [], [], _, _ => rfl
  | a :: as, b :: bs, c :: cs, h12, h23 => by
      simp only [chainsConsistent, Bool.and_eq_true] at h12 h23 ⊢
      have e1 : linkTuple a = linkTuple b := beq_iff_eq.mp h12.1
      have e2 : linkTuple b = linkTuple c := beq_iff_eq.mp h23.1
      exact ⟨beq_iff_eq.mpr (e1.trans e2), T14_2_chainsConsistent_trans as bs cs h12.2 h23.2⟩
  | [], _ :: _, _, h12, _ => by simp [chainsConsistent] at h12
  | _ :: _, [], _, h12, _ => by simp [chainsConsistent] at h12
  | _ :: _, _ :: _, [], _, h23 => by simp [chainsConsistent] at h23
  | [], [], _ :: _, _, h23 => by simp [chainsConsistent] at h23

theorem mergeRevoked_eq_of_canonical_eq (acc : List SignerId) {r1 r2 : List SignerId}
    (h : canonicalRoster r1 = canonicalRoster r2) :
    mergeRevoked acc r1 = mergeRevoked acc r2 := by
  have hperm : r1.Perm r2 := by
    have p1 := canonicalRoster_perm r1
    have p2 := canonicalRoster_perm r2
    rw [h] at p1
    exact p1.symm.trans p2
  have hmem : ∀ x, x ∈ mergeRevoked acc r1 ↔ x ∈ mergeRevoked acc r2 := by
    intro x
    simp only [mem_mergeRevoked_iff, hperm.mem_iff]
  have hp1 := canonicalRoster_perm (dedupRoster (acc ++ r1))
  have hp2 := canonicalRoster_perm (dedupRoster (acc ++ r2))
  have hnd1 : (mergeRevoked acc r1).Nodup := hp1.nodup_iff.mpr (dedupRoster_nodup _)
  have hnd2 : (mergeRevoked acc r2).Nodup := hp2.nodup_iff.mpr (dedupRoster_nodup _)
  have hpermM : (mergeRevoked acc r1).Perm (mergeRevoked acc r2) :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
  have hs1 : (mergeRevoked acc r1).Pairwise (· ≤ ·) := insertionSort_sorted _
  have hs2 : (mergeRevoked acc r2).Pairwise (· ≤ ·) := insertionSort_sorted _
  exact sorted_nat_eq_of_perm hpermM hs1 hs2

theorem T14_2_consistent_chains_agree_final_state : ∀ (cA cB : List HandoffLink) (st : ChainState),
    chainsConsistent cA cB = true →
    finalChainState st cA = finalChainState st cB := by
  intro cA
  induction cA with
  | nil =>
      intro cB st h
      cases cB with
      | nil => rfl
      | cons _ _ => simp [chainsConsistent] at h
  | cons a as ih =>
      intro cB st h
      cases cB with
      | nil => simp [chainsConsistent] at h
      | cons b bs =>
          simp only [chainsConsistent, Bool.and_eq_true] at h
          have ht : linkTuple a = linkTuple b := beq_iff_eq.mp h.1
          simp only [linkTuple, Prod.mk.injEq] at ht
          rcases ht with ⟨_, htoEp, _, htoDig, _, htoSz, _, hfNew, _, _, hrev⟩
          have hst : nextChainState st a = nextChainState st b := by
            simp only [nextChainState, htoEp, htoDig, htoSz, hfNew, mergeRevoked_eq_of_canonical_eq st.accRevoked hrev]
          simp only [finalChainState, hst]
          exact ih bs (nextChainState st b) h.2

theorem T14_2_chain_append_composition : ∀ (c1 c2 : List HandoffLink) (st : ChainState),
    chainStepsValid st (c1 ++ c2) =
    (chainStepsValid st c1 && chainStepsValid (finalChainState st c1) c2) := by
  intro c1
  induction c1 with
  | nil =>
      intro c2 st
      simp [chainStepsValid, finalChainState]
  | cons l rest ih =>
      intro c2 st
      simp only [List.cons_append, chainStepsValid, finalChainState, ih, Bool.and_assoc]

theorem T14_2_finalChainState_append : ∀ (c1 c2 : List HandoffLink) (st : ChainState),
    finalChainState st (c1 ++ c2) = finalChainState (finalChainState st c1) c2 := by
  intro c1
  induction c1 with
  | nil => intro c2 st; rfl
  | cons l rest ih =>
      intro c2 st
      simp only [List.cons_append, finalChainState, ih]

theorem T14_2_compressed_verification_cost_linear (links : List HandoffLink) :
    chainLinkChecks links = links.length := by
  induction links with
  | nil => rfl
  | cons _ rest ih => simp [chainLinkChecks, ih]; omega

theorem T14_2_cross_verifier_chain_divergence_rejected
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hdiv : chainsConsistent inp.chainA inp.chainB = false) :
    allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowChainedHandoffLightClient, hdiv]

theorem T14_2_cross_verifier_target_roster_and_median_agreement
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hallow : allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    let st0 := initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
    finalChainState st0 inp.chainA = finalChainState st0 inp.chainB ∧
    rosterDigest inp.targetRoster = (finalChainState st0 inp.chainA).digest ∧
    (finalChainState st0 inp.chainA).epoch = inp.targetEpoch ∧
    sampleMedian viewA = sampleMedian viewB := by
  unfold allowChainedHandoffLightClient at hallow
  simp only [Bool.and_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨⟨hA, _⟩, hcons⟩, _⟩, _⟩, _⟩, _⟩, hclock⟩
  have hstEq := T14_2_consistent_chains_agree_final_state inp.chainA inp.chainB
    (initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked) hcons
  unfold chainValid at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
  have hdig : rosterDigest inp.targetRoster =
      (finalChainState (initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked) inp.chainA).digest :=
    hA.1.1.2
  have hep : (finalChainState (initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked) inp.chainA).epoch = inp.targetEpoch :=
    hA.1.1.1.1.1.2
  have hni := T12_2_b3_noninterference_and_agreement
    nowTick deltaMax maxSkew inp.targetF expectedSeq inp.targetEpoch
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hclock
  exact ⟨hstEq, hdig, hep, hni.1⟩

/-! ### T14.3 — End-to-End Noninterference, Fail-Closed Monotonicity, Completeness & Locality -/

theorem T14_3_light_client_noninterference
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hallow : allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    (∀ e ∈ d, entryAllowed (effectiveEclipseView localView wm hb) clr e = true) ∧
    (∀ x, (x ∈ inp.anchorRevoked ∨ ∃ l ∈ inp.chainA, x ∈ l.linkRevoked) → x ∉ inp.targetRoster) ∧
    (∀ s ∈ viewA ++ viewB, s.signer ∈ inp.targetRoster ∧ s.epoch = inp.targetEpoch) ∧
    sampleMedian viewA = sampleMedian viewB ∧
    hasEquivocation (viewA ++ viewB ++ echo) = false ∧
    skewLeaseFresh (sampleMedian viewA) wm.leaseTtl nowTick deltaMax = true := by
  unfold allowChainedHandoffLightClient at hallow
  simp only [Bool.and_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨⟨hA, _⟩, _⟩, hactA⟩, hactB⟩, hepA⟩, hepB⟩, hclock⟩
  have hni := T12_2_b3_noninterference_and_agreement
    nowTick deltaMax maxSkew inp.targetF expectedSeq inp.targetEpoch
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d hclock
  refine ⟨hni.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_, hni.1, hni.2.2.1, hni.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro x hx
    exact T14_1_revoked_signer_resurrection_impossible
      inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
      inp.targetEpoch inp.targetRoster inp.targetF inp.chainA hA x hx
  · intro s hs
    rcases List.mem_append.mp hs with hsA | hsB
    · have ha := List.all_eq_true.mp hactA s hsA
      have he := List.all_eq_true.mp hepA s hsA
      simp only [activeMember, Bool.and_eq_true] at ha
      simp only [decide_eq_true_eq] at he
      exact ⟨List.contains_iff_mem.mp ha.1, he⟩
    · have hb' := List.all_eq_true.mp hactB s hsB
      have he := List.all_eq_true.mp hepB s hsB
      simp only [activeMember, Bool.and_eq_true] at hb'
      simp only [decide_eq_true_eq] at he
      exact ⟨List.contains_iff_mem.mp hb'.1, he⟩

theorem T14_3_fail_closed_on_corrupted_chain
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hbad : chainValid inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
      inp.targetEpoch inp.targetRoster inp.targetF inp.chainA = false) :
    allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowChainedHandoffLightClient, hbad]

theorem T14_3_fail_closed_on_stale_target_sample
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (s : SignedSample) (hs : s ∈ viewA) (hstale : s.epoch ≠ inp.targetEpoch) :
    allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = false := by
  have hall : allBoundToEpoch viewA inp.targetEpoch = false := by
    unfold allBoundToEpoch
    rw [List.all_eq_false]
    exact ⟨s, hs, by simp [hstale]⟩
  simp [allowChainedHandoffLightClient, hall]

theorem T14_3_clean_multihop_completeness
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hA : chainValid inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
      inp.targetEpoch inp.targetRoster inp.targetF inp.chainA = true)
    (hB : chainValid inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
      inp.targetEpoch inp.targetRoster inp.targetF inp.chainB = true)
    (hcons : chainsConsistent inp.chainA inp.chainB = true)
    (hactA : allActiveMembers viewA inp.targetRoster
      (finalChainState (initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked) inp.chainA).accRevoked = true)
    (hactB : allActiveMembers viewB inp.targetRoster
      (finalChainState (initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked) inp.chainA).accRevoked = true)
    (hepA : allBoundToEpoch viewA inp.targetEpoch = true)
    (hepB : allBoundToEpoch viewB inp.targetEpoch = true)
    (hclock : allowEquivQuorumClock nowTick deltaMax maxSkew inp.targetF expectedSeq inp.targetEpoch
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true) :
    allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d = true := by
  simp [allowChainedHandoffLightClient, hA, hB, hcons, hactA, hactB, hepA, hepB, hclock]

theorem T14_3_digest_merge_iff
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr (d1 ++ d2) =
    (allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d1 &&
     allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d2) := by
  unfold allowChainedHandoffLightClient
  dsimp only
  rw [T12_3_digest_merge_iff]
  generalize
    (chainValid inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
      inp.targetEpoch inp.targetRoster inp.targetF inp.chainA &&
     chainValid inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked
      inp.targetEpoch inp.targetRoster inp.targetF inp.chainB &&
     chainsConsistent inp.chainA inp.chainB &&
     allActiveMembers viewA inp.targetRoster
      (finalChainState (initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked) inp.chainA).accRevoked &&
     allActiveMembers viewB inp.targetRoster
      (finalChainState (initChainState inp.anchorEpoch inp.anchorRosterDigest inp.anchorRosterSize inp.anchorF inp.anchorRevoked) inp.chainA).accRevoked &&
     allBoundToEpoch viewA inp.targetEpoch &&
     allBoundToEpoch viewB inp.targetEpoch) = pre
  cases pre <;> simp

theorem T14_3_partition_locality
    (inp : LightClientInput)
    (nowTick deltaMax maxSkew expectedSeq : Nat)
    (viewA viewB echo : List SignedSample)
    (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) (p : Principal) (k : Epoch)
    (hunrel : ∀ e ∈ d, e.principal ≠ p) :
    let localView' : EpochVec := fun q => if q = p then k else localView q
    allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView' wm hb minWmSeq minHbSeq clr d =
    allowChainedHandoffLightClient inp nowTick deltaMax maxSkew expectedSeq
      viewA viewB echo localView wm hb minWmSeq minHbSeq clr d := by
  intro localView'
  unfold allowChainedHandoffLightClient
  rw [T12_3_partition_locality nowTick deltaMax maxSkew inp.targetF expectedSeq inp.targetEpoch
    viewA viewB echo localView wm hb minWmSeq minHbSeq clr d p k hunrel]

/-! ### Concrete Witnesses (T14.1 Forgery Counterexample & T14.3 Clean 3-Hop Chain) -/

private def exLink0 : HandoffLink :=
  { fromEpoch := 3, toEpoch := 4
    fromRosterDigest := rosterDigest [1, 2, 3, 4]
    toRosterDigest := rosterDigest [1, 2, 3, 5]
    fromRosterSize := 4, toRosterSize := 4, fOld := 1, fNew := 1
    oldEndorserCount := 3, newEndorserCount := 3
    oldAggSigValid := true, newAggSigValid := true
    linkRevoked := [4], linkRevocationJustified := true
    fromRevokedDigest := revokedDigest [], toRevokedDigest := revokedDigest [4]
    revokedSignerIncluded := false, equivocatingLink := false }

private def exLink1 : HandoffLink :=
  { fromEpoch := 4, toEpoch := 5
    fromRosterDigest := rosterDigest [1, 2, 3, 5]
    toRosterDigest := rosterDigest [1, 2, 5, 6]
    fromRosterSize := 4, toRosterSize := 4, fOld := 1, fNew := 1
    oldEndorserCount := 3, newEndorserCount := 3
    oldAggSigValid := true, newAggSigValid := true
    linkRevoked := [3], linkRevocationJustified := true
    fromRevokedDigest := revokedDigest [4], toRevokedDigest := revokedDigest [3, 4]
    revokedSignerIncluded := false, equivocatingLink := false }

private def exLink2 : HandoffLink :=
  { fromEpoch := 5, toEpoch := 6
    fromRosterDigest := rosterDigest [1, 2, 5, 6]
    toRosterDigest := rosterDigest [1, 5, 6, 7]
    fromRosterSize := 4, toRosterSize := 4, fOld := 1, fNew := 1
    oldEndorserCount := 3, newEndorserCount := 3
    oldAggSigValid := true, newAggSigValid := true
    linkRevoked := [], linkRevocationJustified := true
    fromRevokedDigest := revokedDigest [3, 4], toRevokedDigest := revokedDigest [3, 4]
    revokedSignerIncluded := false, equivocatingLink := false }

private def exCleanChain : List HandoffLink := [exLink0, exLink1, exLink2]

private def exTargetSamples : List SignedSample :=
  [ ⟨1, 20, 6, 95, true⟩, ⟨5, 20, 6, 96, true⟩,
    ⟨6, 20, 6, 97, true⟩, ⟨7, 20, 6, 96, true⟩ ]

private def exCleanInput : LightClientInput :=
  { anchorEpoch := 3
    anchorRosterDigest := rosterDigest [1, 2, 3, 4]
    anchorRosterSize := 4
    anchorF := 1
    anchorRevoked := []
    targetEpoch := 6
    targetRoster := [1, 5, 6, 7]
    targetF := 1
    chainA := exCleanChain
    chainB := exCleanChain }

private def exSpoofedAnchorInput : LightClientInput :=
  { exCleanInput with anchorRosterDigest := rosterDigest [1, 2, 4, 99] }

theorem T14_1_naive_light_client_forgery_witness :
    naiveLightClientAccepted exSpoofedAnchorInput.chainA = true ∧
    chainValid exSpoofedAnchorInput.anchorEpoch exSpoofedAnchorInput.anchorRosterDigest
      exSpoofedAnchorInput.anchorRosterSize exSpoofedAnchorInput.anchorF exSpoofedAnchorInput.anchorRevoked
      exSpoofedAnchorInput.targetEpoch exSpoofedAnchorInput.targetRoster exSpoofedAnchorInput.targetF
      exSpoofedAnchorInput.chainA = false ∧
    allowChainedHandoffLightClient exSpoofedAnchorInput 100 5 5 20
      exTargetSamples exTargetSamples [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = false := by
  decide

theorem T14_3_clean_3hop_witness :
    chainLinkChecks exCleanChain = 3 ∧
    chainValid exCleanInput.anchorEpoch exCleanInput.anchorRosterDigest
      exCleanInput.anchorRosterSize exCleanInput.anchorF exCleanInput.anchorRevoked
      exCleanInput.targetEpoch exCleanInput.targetRoster exCleanInput.targetF
      exCleanInput.chainA = true ∧
    allowChainedHandoffLightClient exCleanInput 100 5 5 20
      exTargetSamples exTargetSamples.reverse [] (fun _ => 0)
      ⟨fun _ => 0, 10, 0, 20, true⟩ ⟨fun _ => 0, 10, 0, 20, true⟩ 0 0
      (fun _ _ => Level.secret) [⟨0, Level.pub, 0⟩] = true := by
  decide

end AC.ChainedHandoffLightClient
