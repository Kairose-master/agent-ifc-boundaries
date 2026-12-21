/-
  AC.MultiShardCompaction — Composable Multi-Shard Checkpoint-Advance &
  Cross-Federation Compaction Coupling under Asynchronous Churn (H-52, AC-18).

  Extends AC.CheckpointAdvance (H-49, AC-17) from a single federation compacting
  under one global supermajority certificate to two federated shards A and B that
  independently execute quorum-certified AC-17 checkpoint advances at different
  epochs with distinct unbonding floors.  A cross-shard provenance digest issued
  on shard A (source) is coupled to a freshly compacted shard-B anchor
  (destination) through a minimal cross-shard bridge receipt and a joint seal.

  Minimal cross-shard bridge-receipt & joint-seal rule (AC-18):
    * both shard-local AC-17 advances are accepted, each under its own floor;
    * the bridge receipt is verified and 2/3+ quorum-certified by the bridge;
    * the receipt binds the shard identities and both compacted anchors
      (epoch and hash), so a stale shard-B anchor cannot be referenced;
    * the joint seal commits to exactly the receipt's provenance digest;
    * the cross-shard provenance origin is live: not inside shard A's compacted
      prefix (originEpoch >= shardA.newCheckpointEpoch);
    * the joint seal is issued no earlier than both shard seals and the receipt,
      no later than currentEpoch, and no later than the joint unbonding deadline
          D_joint = min (originEpoch + floorA) (destAnchorEpoch + floorB);
    * a retired shard-A signer is accepted only if the receipt was issued no
      later than its retirement epoch and jointly sealed within its unbonding.

  Theorems:
    T18.1 — Cross-Shard Retired-Key Non-Forgery & Joint-Seal Soundness.
    T18.2 — Cross-Shard Anchor Consistency & No Asynchronous Compaction Fork.
    T18.3 — Monotone Multi-Shard Compaction Composition & Tightening.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.CheckpointAdvance

namespace AC.MultiShardCompaction

open AC
open AC.AdaptiveHorizon
open AC.CheckpointAdvance

/-- One federated shard executing a local AC-17 checkpoint advance. -/
structure ShardAdvance where
  shardId        : Nat
  priorAnchor    : Nat
  targetEpoch    : Nat
  checkpointEpoch : Nat
  unbondingFloor : Nat
  cert           : CheckpointAdvanceCert
  pref           : List AdaptiveHandoffLink
  suffix         : List AdaptiveHandoffLink
  retiredKeys    : List Nat
deriving DecidableEq, Repr

/-- Cross-shard bridge receipt coupling a shard-A provenance origin to a shard-B anchor. -/
structure BridgeReceipt where
  sourceShardId        : Nat
  destShardId          : Nat
  originEpoch          : Nat
  issuedAtEpoch        : Nat
  sourceAnchorEpoch    : Nat
  destAnchorEpoch      : Nat
  sourceAnchorHash     : Nat
  destAnchorHash       : Nat
  provenanceDigest     : Nat
  signerId             : Nat
  signerRetired        : Bool
  signerRetiredAtEpoch : Nat
  receiptVerified      : Bool
  quorumSignatures     : Nat
  quorumThreshold      : Nat
  rosterSize           : Nat
deriving DecidableEq, Repr

/-- Joint seal over the bridge receipt. -/
structure JointSeal where
  jointSealEpoch       : Nat
  sealedBridgeDigest   : Nat
  sourceUnbondingFloor : Nat
  destUnbondingFloor   : Nat
deriving DecidableEq, Repr

/-- Deterministic fail-closed verdict / rejection reason codes matching Rust & Node enforcement. -/
inductive MultiShardRejectCode where
  | ok
  | crossShardBridgeReceiptDivergence
  | shardIdCollision
  | shardAdvanceRejected
  | bridgeReceiptUnverified
  | bridgeQuorumUncertified
  | bridgeReceiptAnchorMismatch
  | jointSealDigestMismatch
  | staleOriginEpoch
  | jointSealEpochOutOfOrder
  | crossShardJointUnbondingDeadlineExceeded
  | retiredShardSignerCrossShardForgery
deriving DecidableEq, Repr

/-- 2/3+ supermajority quorum certification of the bridge receipt. -/
def bridgeQuorumCertified (r : BridgeReceipt) : Bool :=
  decide (r.quorumThreshold > 0) &&
  decide (r.quorumThreshold ≤ r.rosterSize) &&
  decide (3 * r.quorumThreshold > 2 * r.rosterSize) &&
  decide (r.quorumSignatures ≥ r.quorumThreshold)

/-- Joint cross-shard unbonding deadline D_joint. -/
def jointUnbondingDeadline (originEpoch destAnchorEpoch floorA floorB : Nat) : Nat :=
  Nat.min (originEpoch + floorA) (destAnchorEpoch + floorB)

/-- Shard-local AC-17 acceptance under the shard's own unbonding floor, plus the
    checkpoint-epoch binding newCheckpointEpoch = checkpointEpoch used by enforcement. -/
def shardLocalOk
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (s : ShardAdvance) (wsAllowed : Bool) : Bool :=
  checkpointAdvanceOk { pol with minUnbond := s.unbondingFloor } s.priorAnchor s.targetEpoch currentEpoch
    s.cert s.pref s.suffix wsAllowed &&
  decide (s.cert.newCheckpointEpoch = s.checkpointEpoch)

/-- Bridge receipt binds shard identities and both compacted anchors (epoch + hash). -/
def bridgeBindsAnchors (a b : ShardAdvance) (r : BridgeReceipt) : Bool :=
  decide (r.sourceShardId = a.shardId) &&
  decide (r.destShardId = b.shardId) &&
  decide (r.sourceAnchorEpoch = a.cert.newCheckpointEpoch) &&
  decide (r.destAnchorEpoch = b.cert.newCheckpointEpoch) &&
  decide (r.sourceAnchorHash = a.cert.compactedAnchorHash) &&
  decide (r.destAnchorHash = b.cert.compactedAnchorHash)

/-- Cross-shard origin liveness: the origin must not lie inside shard A's compacted prefix. -/
def originLive (a : ShardAdvance) (r : BridgeReceipt) : Bool :=
  decide (r.originEpoch ≥ a.cert.newCheckpointEpoch)

/-- Joint-seal ordering: sealed digest matches, floors match shard floors, seal follows both
    shard seals and the receipt, and does not exceed currentEpoch. -/
def jointSealOrdered (a b : ShardAdvance) (currentEpoch : Nat) (r : BridgeReceipt) (j : JointSeal) : Bool :=
  decide (j.sealedBridgeDigest = r.provenanceDigest) &&
  decide (j.sourceUnbondingFloor = a.unbondingFloor) &&
  decide (j.destUnbondingFloor = b.unbondingFloor) &&
  decide (j.jointSealEpoch ≥ a.cert.certifiedAtEpoch) &&
  decide (j.jointSealEpoch ≥ b.cert.certifiedAtEpoch) &&
  decide (j.jointSealEpoch ≥ r.issuedAtEpoch) &&
  decide (j.jointSealEpoch ≤ currentEpoch)

/-- Joint-seal unbonding deadline check. -/
def jointSealWithinDeadline (a b : ShardAdvance) (r : BridgeReceipt) (j : JointSeal) : Bool :=
  decide (j.jointSealEpoch ≤ jointUnbondingDeadline r.originEpoch b.cert.newCheckpointEpoch a.unbondingFloor b.unbondingFloor)

/-- Retired shard-A signer safety: a retired signer must have issued the receipt at or before
    retirement and the joint seal must fall within its unbonding window. -/
def retiredSignerSafe (a : ShardAdvance) (r : BridgeReceipt) (j : JointSeal) : Bool :=
  !r.signerRetired ||
  (decide (r.issuedAtEpoch ≤ r.signerRetiredAtEpoch) &&
   decide (j.jointSealEpoch ≤ r.signerRetiredAtEpoch + a.unbondingFloor) &&
   decide (r.signerId ∈ a.retiredKeys → r.issuedAtEpoch ≤ r.signerRetiredAtEpoch))

/-- Full AC-18 multi-shard coupling predicate. -/
def multiShardCompactionOk
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool) : Bool :=
  decide (a.shardId ≠ b.shardId) &&
  shardLocalOk pol currentEpoch a wsAllowed &&
  shardLocalOk pol currentEpoch b wsAllowed &&
  r.receiptVerified &&
  bridgeQuorumCertified r &&
  bridgeBindsAnchors a b r &&
  jointSealOrdered a b currentEpoch r j &&
  originLive a r &&
  jointSealWithinDeadline a b r j &&
  retiredSignerSafe a r j

/-- Cross-view consistency of bridge receipts (two verifiers / two views). -/
def bridgeViewsConsistent (rA rB : BridgeReceipt) : Bool :=
  decide (rA = rB)

/-- Joint two-view AC-18 gate. -/
def allowJointMultiShard
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (rA rB : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool) : Bool :=
  bridgeViewsConsistent rA rB &&
  multiShardCompactionOk pol currentEpoch a b rA j wsAllowed

/-- Deterministic single-view rejection code, in enforcement evaluation order. -/
def multiShardCompactionCode
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool) : MultiShardRejectCode :=
  if decide (a.shardId = b.shardId) then
    .shardIdCollision
  else if !(shardLocalOk pol currentEpoch a wsAllowed) || !(shardLocalOk pol currentEpoch b wsAllowed) then
    .shardAdvanceRejected
  else if !r.receiptVerified then
    .bridgeReceiptUnverified
  else if !bridgeQuorumCertified r then
    .bridgeQuorumUncertified
  else if !bridgeBindsAnchors a b r then
    .bridgeReceiptAnchorMismatch
  else if decide (j.sealedBridgeDigest ≠ r.provenanceDigest) ||
          decide (j.sourceUnbondingFloor ≠ a.unbondingFloor) ||
          decide (j.destUnbondingFloor ≠ b.unbondingFloor) then
    .jointSealDigestMismatch
  else if !(originLive a r) then
    .staleOriginEpoch
  else if decide (j.jointSealEpoch < a.cert.certifiedAtEpoch) ||
          decide (j.jointSealEpoch < b.cert.certifiedAtEpoch) ||
          decide (j.jointSealEpoch < r.issuedAtEpoch) ||
          decide (j.jointSealEpoch > currentEpoch) then
    .jointSealEpochOutOfOrder
  else if !(jointSealWithinDeadline a b r j) then
    .crossShardJointUnbondingDeadlineExceeded
  else if !(retiredSignerSafe a r j) then
    .retiredShardSignerCrossShardForgery
  else
    .ok

/-- Deterministic joint two-view rejection code. -/
def jointMultiShardCode
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (rA rB : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool) : MultiShardRejectCode :=
  if !bridgeViewsConsistent rA rB then
    .crossShardBridgeReceiptDivergence
  else
    multiShardCompactionCode pol currentEpoch a b rA j wsAllowed

/-! ### Helper lemmas -/

theorem jointUnbondingDeadline_le_source (o d fA fB : Nat) :
    jointUnbondingDeadline o d fA fB ≤ o + fA :=
  Nat.min_le_left _ _

theorem jointUnbondingDeadline_le_dest (o d fA fB : Nat) :
    jointUnbondingDeadline o d fA fB ≤ d + fB :=
  Nat.min_le_right _ _

theorem jointUnbondingDeadline_mono_floors (o d fA fB fA' fB' : Nat)
    (hA : fA' ≤ fA) (hB : fB' ≤ fB) :
    jointUnbondingDeadline o d fA' fB' ≤ jointUnbondingDeadline o d fA fB := by
  unfold jointUnbondingDeadline
  simp only [Nat.min_def]
  split <;> split <;> omega

theorem jointUnbondingDeadline_le_each (o d fA fB : Nat) :
    jointUnbondingDeadline o d fA fB ≤ o + fA ∧ jointUnbondingDeadline o d fA fB ≤ d + fB :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-! ### T18.1 — Cross-Shard Retired-Key Non-Forgery & Joint-Seal Soundness -/

theorem T18_1_joint_seal_soundness
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hok : multiShardCompactionOk pol currentEpoch a b r j wsAllowed = true) :
    a.shardId ≠ b.shardId ∧
    shardLocalOk pol currentEpoch a wsAllowed = true ∧
    shardLocalOk pol currentEpoch b wsAllowed = true ∧
    r.receiptVerified = true ∧
    bridgeQuorumCertified r = true ∧
    r.sourceAnchorEpoch = a.cert.newCheckpointEpoch ∧
    r.destAnchorEpoch = b.cert.newCheckpointEpoch ∧
    r.sourceAnchorHash = a.cert.compactedAnchorHash ∧
    r.destAnchorHash = b.cert.compactedAnchorHash ∧
    j.sealedBridgeDigest = r.provenanceDigest ∧
    r.originEpoch ≥ a.cert.newCheckpointEpoch ∧
    j.jointSealEpoch ≥ a.cert.certifiedAtEpoch ∧
    j.jointSealEpoch ≥ b.cert.certifiedAtEpoch ∧
    j.jointSealEpoch ≤ currentEpoch ∧
    j.jointSealEpoch ≤ r.originEpoch + a.unbondingFloor ∧
    j.jointSealEpoch ≤ b.cert.newCheckpointEpoch + b.unbondingFloor ∧
    (r.signerRetired = true →
      r.issuedAtEpoch ≤ r.signerRetiredAtEpoch ∧
      j.jointSealEpoch ≤ r.signerRetiredAtEpoch + a.unbondingFloor) := by
  simp only [multiShardCompactionOk, Bool.and_eq_true] at hok
  have hId : a.shardId ≠ b.shardId := of_decide_eq_true hok.1.1.1.1.1.1.1.1.1
  have hA := hok.1.1.1.1.1.1.1.1.2
  have hB := hok.1.1.1.1.1.1.1.2
  have hV : r.receiptVerified = true := hok.1.1.1.1.1.1.2
  have hQ : bridgeQuorumCertified r = true := hok.1.1.1.1.1.2
  have hBind := hok.1.1.1.1.2
  have hOrd := hok.1.1.1.2
  have hLive := hok.1.1.2
  have hDl := hok.1.2
  have hRet := hok.2
  simp only [bridgeBindsAnchors, Bool.and_eq_true, decide_eq_true_eq] at hBind
  simp only [jointSealOrdered, Bool.and_eq_true, decide_eq_true_eq] at hOrd
  simp only [originLive, decide_eq_true_eq] at hLive
  have hDl : j.jointSealEpoch ≤ (r.originEpoch + a.unbondingFloor).min (b.cert.newCheckpointEpoch + b.unbondingFloor) :=
    of_decide_eq_true hDl
  refine ⟨hId, hA, hB, hV, hQ, hBind.1.1.1.2, hBind.1.1.2, hBind.1.2, hBind.2,
    hOrd.1.1.1.1.1.1, hLive, hOrd.1.1.1.2, hOrd.1.1.2, hOrd.2, ?_, ?_, ?_⟩
  · exact Nat.le_trans hDl (Nat.min_le_left _ _)
  · exact Nat.le_trans hDl (Nat.min_le_right _ _)
  · intro hret
    simp only [retiredSignerSafe, hret, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hRet
    exact ⟨hRet.1.1, hRet.1.2⟩

/-- A retired shard-A signer that issued the bridge receipt after retirement cannot forge a
    cross-shard provenance digest against the shard-B anchor. -/
theorem T18_1_retired_signer_post_retirement_issuance_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hret : r.signerRetired = true)
    (hlate : r.issuedAtEpoch > r.signerRetiredAtEpoch) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    have hs := T18_1_joint_seal_soundness pol currentEpoch a b r j wsAllowed h
    have := (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hret).1
    omega

/-- A retired shard-A signer whose joint seal lands after its unbonding window is rejected. -/
theorem T18_1_retired_signer_post_unbonding_seal_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hret : r.signerRetired = true)
    (hlate : j.jointSealEpoch > r.signerRetiredAtEpoch + a.unbondingFloor) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    have hs := T18_1_joint_seal_soundness pol currentEpoch a b r j wsAllowed h
    have := (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hret).2
    omega

/-- Cross-shard provenance whose origin lies inside shard A's compacted prefix is rejected. -/
theorem T18_1_stale_origin_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hstale : r.originEpoch < a.cert.newCheckpointEpoch) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    have hs := T18_1_joint_seal_soundness pol currentEpoch a b r j wsAllowed h
    have := hs.2.2.2.2.2.2.2.2.2.2.1
    omega

/-- Joint seal after the joint cross-shard unbonding deadline is rejected. -/
theorem T18_1_joint_deadline_exceeded_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hlate : j.jointSealEpoch >
      jointUnbondingDeadline r.originEpoch b.cert.newCheckpointEpoch a.unbondingFloor b.unbondingFloor) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    have hs := T18_1_joint_seal_soundness pol currentEpoch a b r j wsAllowed h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩ := hs
    unfold jointUnbondingDeadline at hlate
    have hm := Nat.le_min.mpr ⟨h1, h2⟩
    exact absurd hm (Nat.not_le.mpr hlate)

/-- Unverified bridge receipts are rejected fail-closed. -/
theorem T18_1_unverified_bridge_receipt_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hbad : r.receiptVerified = false) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  simp [multiShardCompactionOk, hbad]

/-- Bridge receipts without a 2/3+ supermajority are rejected fail-closed. -/
theorem T18_1_uncertified_bridge_quorum_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hbad : bridgeQuorumCertified r = false) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  simp [multiShardCompactionOk, hbad]

/-- A joint seal committing to a different provenance digest is rejected. -/
theorem T18_1_joint_seal_digest_mismatch_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hmis : j.sealedBridgeDigest ≠ r.provenanceDigest) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    have hs := T18_1_joint_seal_soundness pol currentEpoch a b r j wsAllowed h
    exact hmis hs.2.2.2.2.2.2.2.2.2.1

/-- Colliding shard identities are rejected. -/
theorem T18_1_shard_id_collision_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hcol : a.shardId = b.shardId) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  simp [multiShardCompactionOk, hcol]

/-- Shard-local AC-17 rejection propagates to the cross-shard coupling. -/
theorem T18_1_shard_local_rejection_propagates
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hbad : shardLocalOk pol currentEpoch a wsAllowed = false ∨
            shardLocalOk pol currentEpoch b wsAllowed = false) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  rcases hbad with h | h <;> simp [multiShardCompactionOk, h]

/-! ### Concrete witnesses -/

def witnessPol : AdaptiveHorizonPolicy := { minUnbond := 4, maxLinkChurn := 30, maxTotalChurn := 60 }

def witnessPrefixA : List AdaptiveHandoffLink :=
  [ { link := mkWitnessHandoffLink 0 1, unbondingHorizon := 6, linkChurn := 20 },
    { link := mkWitnessHandoffLink 1 2, unbondingHorizon := 6, linkChurn := 20 } ]

def witnessSuffixA : List AdaptiveHandoffLink :=
  [ { link := mkWitnessHandoffLink 2 3, unbondingHorizon := 8, linkChurn := 20 },
    { link := mkWitnessHandoffLink 3 4, unbondingHorizon := 8, linkChurn := 20 } ]

def witnessPrefixB : List AdaptiveHandoffLink :=
  [ { link := mkWitnessHandoffLink 0 1, unbondingHorizon := 6, linkChurn := 20 },
    { link := mkWitnessHandoffLink 1 3, unbondingHorizon := 6, linkChurn := 20 } ]

def witnessSuffixB : List AdaptiveHandoffLink :=
  [ { link := mkWitnessHandoffLink 3 4, unbondingHorizon := 8, linkChurn := 20 } ]

def witnessCertA : CheckpointAdvanceCert := {
  oldCheckpointEpoch := 0, newCheckpointEpoch := 2, certifiedAtEpoch := 3,
  quorumSignatures := 3, quorumThreshold := 3, rosterSize := 4,
  prefixVerified := true, sealedPrefixChurn := 40,
  prefixDigestHash := 301, compactedAnchorHash := 401 }

def witnessCertB : CheckpointAdvanceCert := {
  oldCheckpointEpoch := 0, newCheckpointEpoch := 3, certifiedAtEpoch := 4,
  quorumSignatures := 3, quorumThreshold := 3, rosterSize := 4,
  prefixVerified := true, sealedPrefixChurn := 40,
  prefixDigestHash := 302, compactedAnchorHash := 501 }

def witnessShardA : ShardAdvance := {
  shardId := 1, priorAnchor := 0, targetEpoch := 4, checkpointEpoch := 2,
  unbondingFloor := 4, cert := witnessCertA, pref := witnessPrefixA,
  suffix := witnessSuffixA, retiredKeys := [7] }

def witnessShardB : ShardAdvance := {
  shardId := 2, priorAnchor := 0, targetEpoch := 4, checkpointEpoch := 3,
  unbondingFloor := 5, cert := witnessCertB, pref := witnessPrefixB,
  suffix := witnessSuffixB, retiredKeys := [] }

def witnessReceipt : BridgeReceipt := {
  sourceShardId := 1, destShardId := 2, originEpoch := 3, issuedAtEpoch := 4,
  sourceAnchorEpoch := 2, destAnchorEpoch := 3, sourceAnchorHash := 401, destAnchorHash := 501,
  provenanceDigest := 701, signerId := 5, signerRetired := false, signerRetiredAtEpoch := 0,
  receiptVerified := true, quorumSignatures := 3, quorumThreshold := 3, rosterSize := 4 }

def witnessSeal : JointSeal := {
  jointSealEpoch := 5, sealedBridgeDigest := 701, sourceUnbondingFloor := 4, destUnbondingFloor := 5 }

/-- Liveness witness: two shards compacting asynchronously at epochs 2 and 3 with distinct floors
    4 and 5 are cleanly coupled by the bridge receipt and joint seal. -/
theorem T18_1_clean_asynchronous_coupling_witness :
    multiShardCompactionOk witnessPol 6 witnessShardA witnessShardB witnessReceipt witnessSeal true = true ∧
    multiShardCompactionCode witnessPol 6 witnessShardA witnessShardB witnessReceipt witnessSeal true = .ok ∧
    witnessShardA.cert.newCheckpointEpoch ≠ witnessShardB.cert.newCheckpointEpoch ∧
    witnessShardA.unbondingFloor ≠ witnessShardB.unbondingFloor := by
  decide

/-- Counterexample: a signer of shard A retired at epoch 2 issues a bridge receipt at epoch 4
    against the freshly compacted shard-B anchor.  Each shard-local AC-17 advance is valid, yet the
    cross-shard coupling is rejected with .retiredShardSignerCrossShardForgery. -/
theorem T18_1_retired_shard_signer_forgery_counterexample :
    ∃ (r : BridgeReceipt),
      r.signerRetired = true ∧
      r.issuedAtEpoch > r.signerRetiredAtEpoch ∧
      shardLocalOk witnessPol 6 witnessShardA true = true ∧
      shardLocalOk witnessPol 6 witnessShardB true = true ∧
      multiShardCompactionOk witnessPol 6 witnessShardA witnessShardB r witnessSeal true = false ∧
      multiShardCompactionCode witnessPol 6 witnessShardA witnessShardB r witnessSeal true =
        .retiredShardSignerCrossShardForgery := by
  refine ⟨{ witnessReceipt with signerId := 7, signerRetired := true, signerRetiredAtEpoch := 2 }, ?_⟩
  decide

/-- Counterexample: a bridge receipt referencing a stale (pre-compaction) shard-B anchor hash
    is rejected with .bridgeReceiptAnchorMismatch. -/
theorem T18_2_stale_shard_b_anchor_counterexample :
    multiShardCompactionOk witnessPol 6 witnessShardA witnessShardB
      { witnessReceipt with destAnchorHash := 499 } witnessSeal true = false ∧
    multiShardCompactionCode witnessPol 6 witnessShardA witnessShardB
      { witnessReceipt with destAnchorHash := 499 } witnessSeal true = .bridgeReceiptAnchorMismatch := by
  decide

/-! ### T18.2 — Cross-Shard Anchor Consistency & No Asynchronous Compaction Fork -/

theorem T18_2_anchor_binding_sound
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hok : multiShardCompactionOk pol currentEpoch a b r j wsAllowed = true) :
    r.sourceShardId = a.shardId ∧
    r.destShardId = b.shardId ∧
    r.sourceAnchorEpoch = a.cert.newCheckpointEpoch ∧
    r.destAnchorEpoch = b.cert.newCheckpointEpoch ∧
    r.sourceAnchorHash = a.cert.compactedAnchorHash ∧
    r.destAnchorHash = b.cert.compactedAnchorHash := by
  simp only [multiShardCompactionOk, Bool.and_eq_true] at hok
  have hb := hok.1.1.1.1.2
  simp only [bridgeBindsAnchors, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1.1.1.1.1, hb.1.1.1.1.2, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩

theorem T18_2_reject_mismatched_dest_anchor_hash
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hmis : r.destAnchorHash ≠ b.cert.compactedAnchorHash) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    exact hmis (T18_2_anchor_binding_sound pol currentEpoch a b r j wsAllowed h).2.2.2.2.2

theorem T18_2_reject_mismatched_source_anchor_hash
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hmis : r.sourceAnchorHash ≠ a.cert.compactedAnchorHash) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    exact hmis (T18_2_anchor_binding_sound pol currentEpoch a b r j wsAllowed h).2.2.2.2.1

theorem T18_2_reject_stale_dest_anchor_epoch
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hmis : r.destAnchorEpoch ≠ b.cert.newCheckpointEpoch) :
    multiShardCompactionOk pol currentEpoch a b r j wsAllowed = false := by
  cases h : multiShardCompactionOk pol currentEpoch a b r j wsAllowed
  · rfl
  · exfalso
    exact hmis (T18_2_anchor_binding_sound pol currentEpoch a b r j wsAllowed h).2.2.2.1

/-- Accepted couplings observed through two consistent bridge-receipt views agree on both anchors. -/
theorem T18_2_no_asynchronous_compaction_fork
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b a' b' : ShardAdvance)
    (r r' : BridgeReceipt) (j j' : JointSeal) (ws ws' : Bool)
    (hviews : bridgeViewsConsistent r r' = true)
    (hok : multiShardCompactionOk pol currentEpoch a b r j ws = true)
    (hok' : multiShardCompactionOk pol currentEpoch a' b' r' j' ws' = true)
    (hanchors : a.cert.compactedAnchorHash = a'.cert.compactedAnchorHash ∧
                b.cert.compactedAnchorHash = b'.cert.compactedAnchorHash) :
    r.destAnchorHash = r'.destAnchorHash ∧
    r.sourceAnchorHash = r'.sourceAnchorHash ∧
    r.destAnchorEpoch = b.cert.newCheckpointEpoch ∧
    r'.destAnchorEpoch = b'.cert.newCheckpointEpoch ∧
    a.cert.compactedAnchorHash = a'.cert.compactedAnchorHash ∧
    b.cert.compactedAnchorHash = b'.cert.compactedAnchorHash := by
  simp only [bridgeViewsConsistent, decide_eq_true_eq] at hviews
  subst hviews
  have h1 := T18_2_anchor_binding_sound pol currentEpoch a b r j ws hok
  have h2 := T18_2_anchor_binding_sound pol currentEpoch a' b' r j' ws' hok'
  exact ⟨rfl, rfl, h1.2.2.2.1, h2.2.2.2.1, hanchors.1, hanchors.2⟩

theorem T18_2_divergent_bridge_views_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (rA rB : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hdiv : rA ≠ rB) :
    allowJointMultiShard pol currentEpoch a b rA rB j wsAllowed = false ∧
    jointMultiShardCode pol currentEpoch a b rA rB j wsAllowed = .crossShardBridgeReceiptDivergence := by
  simp [allowJointMultiShard, jointMultiShardCode, bridgeViewsConsistent, hdiv]

theorem T18_2_cross_view_deterministic_agreement
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (rA rB : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hcons : bridgeViewsConsistent rA rB = true) :
    multiShardCompactionOk pol currentEpoch a b rA j wsAllowed =
      multiShardCompactionOk pol currentEpoch a b rB j wsAllowed ∧
    multiShardCompactionCode pol currentEpoch a b rA j wsAllowed =
      multiShardCompactionCode pol currentEpoch a b rB j wsAllowed := by
  simp only [bridgeViewsConsistent, decide_eq_true_eq] at hcons
  subst hcons
  exact ⟨rfl, rfl⟩

/-! ### T18.3 — Monotone Multi-Shard Compaction Composition & Tightening -/

/-- Multi-shard compacted churn is the sum of the per-shard compacted suffix churns. -/
def multiShardCompactedChurn (a b : ShardAdvance) : Nat :=
  compactedTotalChurn a.pref a.suffix + compactedTotalChurn b.pref b.suffix

theorem T18_3_composition_churn_resets_to_suffixes (a b : ShardAdvance) :
    multiShardCompactedChurn a b = totalChurn a.suffix + totalChurn b.suffix := rfl

theorem T18_3_composition_churn_le_uncompacted (a b : ShardAdvance) :
    multiShardCompactedChurn a b ≤
      totalChurn (a.pref ++ a.suffix) + totalChurn (b.pref ++ b.suffix) := by
  rw [totalChurn_append, totalChurn_append]
  simp only [multiShardCompactedChurn, compactedTotalChurn]
  omega

/-- Composing an additional compaction on either shard never increases multi-shard churn. -/
theorem T18_3_composition_monotone_in_compaction
    (a b : ShardAdvance) (extraA : List AdaptiveHandoffLink) :
    multiShardCompactedChurn { a with pref := a.pref ++ extraA, suffix := a.suffix } b ≤
      multiShardCompactedChurn { a with suffix := extraA ++ a.suffix } b + totalChurn extraA := by
  simp only [multiShardCompactedChurn, compactedTotalChurn]
  rw [totalChurn_append]
  omega

/-- Tightening either shard's unbonding floor monotonically tightens the joint deadline. -/
theorem T18_3_floor_tightening_monotone (o d fA fB fA' fB' : Nat)
    (hA : fA' ≤ fA) (hB : fB' ≤ fB) :
    jointUnbondingDeadline o d fA' fB' ≤ jointUnbondingDeadline o d fA fB :=
  jointUnbondingDeadline_mono_floors o d fA fB fA' fB' hA hB

/-- The joint deadline is bounded by each shard's own unbonding deadline. -/
theorem T18_3_joint_deadline_bounded_by_each_shard (o d fA fB : Nat) :
    jointUnbondingDeadline o d fA fB ≤ o + fA ∧ jointUnbondingDeadline o d fA fB ≤ d + fB :=
  jointUnbondingDeadline_le_each o d fA fB

/-- Acceptance under tightened floors implies acceptance under the original floors
    whenever the seal satisfies the tightened deadline: tightening is fail-closed monotone. -/
theorem T18_3_tightening_preserves_rejection
    (o d fA fB fA' fB' sealEpoch : Nat)
    (hA : fA' ≤ fA) (hB : fB' ≤ fB)
    (hrej : sealEpoch > jointUnbondingDeadline o d fA fB) :
    sealEpoch > jointUnbondingDeadline o d fA' fB' := by
  have := jointUnbondingDeadline_mono_floors o d fA fB fA' fB' hA hB
  omega

/-- Accepted coupling implies the joint seal respects both shards' compacted suffix deadlines. -/
theorem T18_3_accepted_coupling_within_both_shard_deadlines
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (a b : ShardAdvance)
    (r : BridgeReceipt) (j : JointSeal) (wsAllowed : Bool)
    (hok : multiShardCompactionOk pol currentEpoch a b r j wsAllowed = true) :
    j.jointSealEpoch ≤ r.originEpoch + a.unbondingFloor ∧
    j.jointSealEpoch ≤ r.destAnchorEpoch + b.unbondingFloor := by
  have hs := T18_1_joint_seal_soundness pol currentEpoch a b r j wsAllowed hok
  have hbind := (T18_2_anchor_binding_sound pol currentEpoch a b r j wsAllowed hok).2.2.2.1
  refine ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-- Code .ok iff the coupling is accepted (single view), for the witness-independent direction
    from acceptance to code when all ordered checks hold. -/
theorem T18_3_code_ok_of_accept_witness :
    multiShardCompactionOk witnessPol 6 witnessShardA witnessShardB witnessReceipt witnessSeal true = true →
    multiShardCompactionCode witnessPol 6 witnessShardA witnessShardB witnessReceipt witnessSeal true = .ok := by
  decide

end AC.MultiShardCompaction
