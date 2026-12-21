/-
  AC.TransitiveShardBridge — Transitive Multi-Shard Bridge Paths & k-Shard
  Joint-Seal Composition (H-55, AC-19).

  Extends AC.MultiShardCompaction (H-52, AC-18), which couples exactly two shards
  through one bridge receipt and one joint ps, to a path of k >= 2
  asynchronously compacted shards S_0 -> S_1 -> ... -> S_{k-1}.  Adjacent shards
  are joined by k-1 bridge hops; one inductive path ps commits the whole path.
  No quadratic all-pairs receipts or seals are required.

  Minimal transitive bridge-receipt composition rule (AC-19):
    * well formed: k >= 2, exactly k-1 hops, path ps declares sealedShardCount = k;
    * pairwise distinct shard identities;
    * every shard-local AC-17 advance accepted under its own unbonding floor;
    * every hop label-consistent, verified, 2/3+ quorum certified, non-equivocating,
      and not signed by a slashed signer;
    * every hop binds its adjacent shard identities and both compacted anchors;
    * hops chain: hop i starts where hop i-1 ended and relays hop i-1's digest;
    * the path ps commits the inductive digest fold
        d_0 = hop_0.digest,  d_i = 31 * d_{i-1} + hop_i.digest
      and every shard floor;
    * the origin is live on S_0 and relayed unchanged by every hop;
    * the path ps follows every shard ps and hop issuance, <= currentEpoch;
    * pathSealEpoch <= D_path, the inductive accumulator
        acc_0 = originEpoch + floor_0,
        acc_i = min acc_{i-1} (anchor_i + floor_i),
      which equals the minimum of all k per-shard unbonding deadlines;
    * a retired signer of hop i issued at or before retirement and the path ps
      falls within retiredAt + floor of hop i's source shard.

  Theorems:
    T19.1 — Inductive k-Shard Path Joint-Deadline Soundness & Retired-Key
            Non-Corruptibility (+ endpoint-only deadline blindness counterexample).
    T19.2 — Cross-Verifier Transitive Path Noninterference & Sub-Path
            Concatenation Associativity.
    T19.3 — Ablation Separation A1..A5.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.MultiShardCompaction

namespace AC.TransitiveShardBridge

open AC
open AC.AdaptiveHorizon
open AC.CheckpointAdvance
open AC.MultiShardCompaction

/-- One adjacent bridge hop from shard i to shard i+1 on a transitive path. -/
structure BridgeHop where
  sourceShardId        : Nat
  destShardId          : Nat
  originEpoch          : Nat
  issuedAtEpoch        : Nat
  sourceAnchorEpoch    : Nat
  destAnchorEpoch      : Nat
  sourceAnchorHash     : Nat
  destAnchorHash       : Nat
  provenanceDigest     : Nat
  inboundDigest        : Nat
  signerId             : Nat
  signerRetired        : Bool
  signerRetiredAtEpoch : Nat
  signerSlashed        : Bool
  receiptVerified      : Bool
  nonEquivocation      : Bool
  labelConsistent      : Bool
  quorumSignatures     : Nat
  quorumThreshold      : Nat
  rosterSize           : Nat
deriving DecidableEq, Repr

/-- Inductive path ps committing the whole k-shard path. -/
structure PathSeal where
  pathSealEpoch    : Nat
  sealedPathDigest : Nat
  sealedShardCount : Nat
  sealedFloors     : List Nat
deriving DecidableEq, Repr

/-- Ablation policy: the five AC-19 invariant classes (A1..A5). -/
structure TransitivePolicy where
  enforceLabelJoin         : Bool
  enforceChainAuthorization : Bool
  enforceJointConsistency  : Bool
  enforceDispersionLease   : Bool
  enforceSeqEpochFreshness : Bool
deriving DecidableEq, Repr

def policyB3 : TransitivePolicy := ⟨true, true, true, true, true⟩
def policyA1 : TransitivePolicy := ⟨false, true, true, true, true⟩
def policyA2 : TransitivePolicy := ⟨true, false, true, true, true⟩
def policyA3 : TransitivePolicy := ⟨true, true, false, true, true⟩
def policyA4 : TransitivePolicy := ⟨true, true, true, false, true⟩
def policyA5 : TransitivePolicy := ⟨true, true, true, true, false⟩

/-- Deterministic fail-closed verdict / rejection reason codes matching Rust & Node enforcement. -/
inductive TransitiveRejectCode where
  | ok
  | transitiveBridgePathDivergence
  | pathStructureInvalid
  | shardIdCollision
  | transitiveHopChainBroken
  | shardLocalAdvanceRejected
  | hopLabelInconsistent
  | bridgeHopUnverified
  | bridgeHopQuorumUncertified
  | bridgeHopEquivocation
  | slashedHopSigner
  | bridgeHopAnchorMismatch
  | pathSealDigestMismatch
  | staleOriginEpoch
  | pathSealEpochOutOfOrder
  | pathJointUnbondingDeadlineExceeded
  | retiredHopSignerTransitiveForgery
deriving DecidableEq, Repr

/-! ### Deadline accumulator -/

/-- Per-shard unbonding deadlines: S_0 uses the relayed origin epoch. -/
def shardDeadlines (origin : Nat) : List ShardAdvance → List Nat
  | [] => []
  | s :: rest => (origin + s.unbondingFloor) :: rest.map (fun t => t.cert.newCheckpointEpoch + t.unbondingFloor)

/-- Minimum of a non-empty deadline list (0 on the empty list). -/
def minList : List Nat → Nat
  | [] => 0
  | [d] => d
  | d :: e :: ds => Nat.min d (minList (e :: ds))

/-- Inductive path-ps accumulator over a deadline list. -/
def accumDeadline (ds : List Nat) : Nat := minList ds

/-- Path joint deadline D_path. -/
def pathJointDeadline (origin : Nat) (shards : List ShardAdvance) : Nat :=
  accumDeadline (shardDeadlines origin shards)

/-- Endpoint-only deadline: the unsound shortcut that inspects only S_0 and S_{k-1}. -/
def endpointOnlyDeadline (origin : Nat) (shards : List ShardAdvance) : Nat :=
  match shardDeadlines origin shards with
  | [] => 0
  | d :: ds => Nat.min d (ds.getLast?.getD d)

/-- Inductive digest fold over hops: d_0 = h_0, d_i = 31 * d_{i-1} + h_i. -/
def digestFoldFrom (acc : Nat) : List BridgeHop → Nat
  | [] => acc
  | h :: hs => digestFoldFrom (31 * acc + h.provenanceDigest) hs

def pathDigestFold : List BridgeHop → Nat
  | [] => 0
  | h :: hs => digestFoldFrom h.provenanceDigest hs

/-! ### Predicates -/

def hopQuorumCertified (h : BridgeHop) : Bool :=
  decide (h.quorumThreshold > 0) &&
  decide (h.quorumThreshold ≤ h.rosterSize) &&
  decide (3 * h.quorumThreshold > 2 * h.rosterSize) &&
  decide (h.quorumSignatures ≥ h.quorumThreshold)

def pathWellFormed (shards : List ShardAdvance) (hops : List BridgeHop) (ps : PathSeal) : Bool :=
  decide (shards.length ≥ 2) &&
  decide (hops.length + 1 = shards.length) &&
  decide (ps.sealedShardCount = shards.length)

def shardIdsDistinct (shards : List ShardAdvance) : Bool :=
  decide ((shards.map (fun s => s.shardId)).Nodup)

/-- Consecutive hops chain: hop i starts at the shard where hop i-1 ended and
    relays exactly hop i-1's provenance digest. -/
def hopChainContinuous : List BridgeHop → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    decide (b.sourceShardId = a.destShardId) &&
    decide (b.inboundDigest = a.provenanceDigest) &&
    hopChainContinuous (b :: rest)

def allShardsLocalOk (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat)
    (shards : List ShardAdvance) (wsAllowed : Bool) : Bool :=
  shards.all (fun s => shardLocalOk pol currentEpoch s wsAllowed)

def hopBindsAnchors (src dst : ShardAdvance) (h : BridgeHop) : Bool :=
  decide (h.sourceShardId = src.shardId) &&
  decide (h.destShardId = dst.shardId) &&
  decide (h.sourceAnchorEpoch = src.cert.newCheckpointEpoch) &&
  decide (h.destAnchorEpoch = dst.cert.newCheckpointEpoch) &&
  decide (h.sourceAnchorHash = src.cert.compactedAnchorHash) &&
  decide (h.destAnchorHash = dst.cert.compactedAnchorHash)

/-- Every hop binds its adjacent shards (hop i joins shards[i] and shards[i+1]). -/
def allHopsBindAnchors : List ShardAdvance → List BridgeHop → Bool
  | _, [] => true
  | src :: dst :: rest, h :: hs => hopBindsAnchors src dst h && allHopsBindAnchors (dst :: rest) hs
  | _, _ :: _ => false

def pathSealCommits (shards : List ShardAdvance) (hops : List BridgeHop) (ps : PathSeal) : Bool :=
  decide (ps.sealedPathDigest = pathDigestFold hops) &&
  decide (ps.sealedFloors = shards.map (fun s => s.unbondingFloor))

def originRelayed (hops : List BridgeHop) : Bool :=
  match hops with
  | [] => true
  | h0 :: hs => hs.all (fun h => decide (h.originEpoch = h0.originEpoch))

def originLive (shards : List ShardAdvance) (hops : List BridgeHop) : Bool :=
  match shards, hops with
  | s0 :: _, h0 :: _ => decide (h0.originEpoch ≥ s0.cert.newCheckpointEpoch) && originRelayed hops
  | _, _ => false

def pathSealOrdered (currentEpoch : Nat) (shards : List ShardAdvance) (hops : List BridgeHop)
    (ps : PathSeal) : Bool :=
  shards.all (fun s => decide (ps.pathSealEpoch ≥ s.cert.certifiedAtEpoch)) &&
  hops.all (fun h => decide (ps.pathSealEpoch ≥ h.issuedAtEpoch)) &&
  decide (ps.pathSealEpoch ≤ currentEpoch)

def pathSealWithinDeadline (shards : List ShardAdvance) (hops : List BridgeHop) (ps : PathSeal) : Bool :=
  match hops with
  | [] => false
  | h0 :: _ => decide (ps.pathSealEpoch ≤ pathJointDeadline h0.originEpoch shards)

/-- Retired signer of hop i: issued at or before retirement and sealed within the
    unbonding window of hop i's source shard. -/
def retiredHopSafe (ps : PathSeal) : ShardAdvance → BridgeHop → Bool
  | src, h =>
    !h.signerRetired ||
    (decide (h.issuedAtEpoch ≤ h.signerRetiredAtEpoch) &&
     decide (ps.pathSealEpoch ≤ h.signerRetiredAtEpoch + src.unbondingFloor))

def allRetiredHopsSafe (ps : PathSeal) : List ShardAdvance → List BridgeHop → Bool
  | _, [] => true
  | src :: rest, h :: hs => retiredHopSafe ps src h && allRetiredHopsSafe ps rest hs
  | [], _ :: _ => false

/-- Cross-view consistency of a transitive path (two verifiers / two views). -/
def pathViewsConsistent (shardsA shardsB : List ShardAdvance) (hopsA hopsB : List BridgeHop)
    (sealA sealB : PathSeal) : Bool :=
  decide (shardsA.map (fun s => (s.shardId, s.unbondingFloor)) =
          shardsB.map (fun s => (s.shardId, s.unbondingFloor))) &&
  decide (hopsA = hopsB) &&
  decide (sealA = sealB)

/-! ### Gate -/

/-- Single-view AC-19 transitive path predicate under an ablation policy. -/
def transitiveShardBridgeOk (tp : TransitivePolicy)
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (shards : List ShardAdvance)
    (hops : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool) : Bool :=
  (!tp.enforceJointConsistency ||
    (pathWellFormed shards hops ps && shardIdsDistinct shards && hopChainContinuous hops)) &&
  allShardsLocalOk pol currentEpoch shards wsAllowed &&
  (!tp.enforceLabelJoin || hops.all (fun h => h.labelConsistent)) &&
  (!tp.enforceChainAuthorization ||
    (hops.all (fun h => h.receiptVerified) && hops.all hopQuorumCertified &&
     hops.all (fun h => h.nonEquivocation) && hops.all (fun h => !h.signerSlashed))) &&
  (!tp.enforceDispersionLease || (allHopsBindAnchors shards hops && pathSealCommits shards hops ps)) &&
  (!tp.enforceSeqEpochFreshness ||
    (originLive shards hops && pathSealOrdered currentEpoch shards hops ps &&
     pathSealWithinDeadline shards hops ps && allRetiredHopsSafe ps shards hops))

/-- Joint two-view AC-19 gate. -/
def allowJointTransitiveShardBridge (tp : TransitivePolicy)
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat)
    (shardsA shardsB : List ShardAdvance) (hopsA hopsB : List BridgeHop)
    (sealA sealB : PathSeal) (wsAllowed : Bool) : Bool :=
  (!tp.enforceJointConsistency || pathViewsConsistent shardsA shardsB hopsA hopsB sealA sealB) &&
  transitiveShardBridgeOk tp pol currentEpoch shardsA hopsA sealA wsAllowed

/-- Deterministic joint two-view rejection code, in enforcement evaluation order. -/
def jointTransitiveShardBridgeCode (tp : TransitivePolicy)
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat)
    (shardsA shardsB : List ShardAdvance) (hopsA hopsB : List BridgeHop)
    (sealA sealB : PathSeal) (wsAllowed : Bool) : TransitiveRejectCode :=
  let shards := shardsA
  let hops := hopsA
  let ps := sealA
  if tp.enforceJointConsistency && !pathViewsConsistent shardsA shardsB hopsA hopsB sealA sealB then
    .transitiveBridgePathDivergence
  else if tp.enforceJointConsistency && !pathWellFormed shards hops ps then
    .pathStructureInvalid
  else if tp.enforceJointConsistency && !shardIdsDistinct shards then
    .shardIdCollision
  else if tp.enforceJointConsistency && !hopChainContinuous hops then
    .transitiveHopChainBroken
  else if !allShardsLocalOk pol currentEpoch shards wsAllowed then
    .shardLocalAdvanceRejected
  else if tp.enforceLabelJoin && !hops.all (fun h => h.labelConsistent) then
    .hopLabelInconsistent
  else if tp.enforceChainAuthorization && !hops.all (fun h => h.receiptVerified) then
    .bridgeHopUnverified
  else if tp.enforceChainAuthorization && !hops.all hopQuorumCertified then
    .bridgeHopQuorumUncertified
  else if tp.enforceChainAuthorization && !hops.all (fun h => h.nonEquivocation) then
    .bridgeHopEquivocation
  else if tp.enforceChainAuthorization && !hops.all (fun h => !h.signerSlashed) then
    .slashedHopSigner
  else if tp.enforceDispersionLease && !allHopsBindAnchors shards hops then
    .bridgeHopAnchorMismatch
  else if tp.enforceDispersionLease && !pathSealCommits shards hops ps then
    .pathSealDigestMismatch
  else if tp.enforceSeqEpochFreshness && !originLive shards hops then
    .staleOriginEpoch
  else if tp.enforceSeqEpochFreshness && !pathSealOrdered currentEpoch shards hops ps then
    .pathSealEpochOutOfOrder
  else if tp.enforceSeqEpochFreshness && !pathSealWithinDeadline shards hops ps then
    .pathJointUnbondingDeadlineExceeded
  else if tp.enforceSeqEpochFreshness && !allRetiredHopsSafe ps shards hops then
    .retiredHopSignerTransitiveForgery
  else
    .ok


/-! ### Concrete witnesses -/

def witnessShardM : ShardAdvance := { witnessShardB with shardId := 2 }

def witnessShardC : ShardAdvance := { witnessShardB with shardId := 3 }

def witnessHop0 : BridgeHop := {
  sourceShardId := 1, destShardId := 2, originEpoch := 3, issuedAtEpoch := 4,
  sourceAnchorEpoch := 2, destAnchorEpoch := 3, sourceAnchorHash := 401, destAnchorHash := 501,
  provenanceDigest := 701, inboundDigest := 0, signerId := 5, signerRetired := false,
  signerRetiredAtEpoch := 0, signerSlashed := false, receiptVerified := true,
  nonEquivocation := true, labelConsistent := true,
  quorumSignatures := 3, quorumThreshold := 3, rosterSize := 4 }

def witnessHop1 : BridgeHop := {
  sourceShardId := 2, destShardId := 3, originEpoch := 3, issuedAtEpoch := 4,
  sourceAnchorEpoch := 3, destAnchorEpoch := 3, sourceAnchorHash := 501, destAnchorHash := 501,
  provenanceDigest := 702, inboundDigest := 701, signerId := 6, signerRetired := false,
  signerRetiredAtEpoch := 0, signerSlashed := false, receiptVerified := true,
  nonEquivocation := true, labelConsistent := true,
  quorumSignatures := 3, quorumThreshold := 3, rosterSize := 4 }

def witnessPath : List ShardAdvance := [witnessShardA, witnessShardM, witnessShardC]
def witnessHops : List BridgeHop := [witnessHop0, witnessHop1]
def witnessPathSeal : PathSeal := {
  pathSealEpoch := 5, sealedPathDigest := 31 * 701 + 702, sealedShardCount := 3,
  sealedFloors := [4, 5, 5] }

/-- Intermediate shard M with unbonding floor 1: its deadline 3 + 1 = 4 expires before the
    path seal at 5, while both endpoints remain fresh (deadlines 7 and 8). -/
def blindPath : List ShardAdvance := [witnessShardA, { witnessShardM with unbondingFloor := 1 }, witnessShardC]
def blindSeal : PathSeal := { witnessPathSeal with sealedFloors := [4, 1, 5] }

theorem witness_clean_path_accepted :
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath witnessHops witnessPathSeal true = true ∧
    jointTransitiveShardBridgeCode policyB3 witnessPol 6 witnessPath witnessPath witnessHops witnessHops
      witnessPathSeal witnessPathSeal true = .ok ∧
    pathJointDeadline 3 witnessPath = 7 := by
  decide

/-! ### Helper lemmas -/

theorem minList_single (d : Nat) : minList [d] = d := rfl

theorem minList_cons_cons (d e : Nat) (ds : List Nat) :
    minList (d :: e :: ds) = Nat.min d (minList (e :: ds)) := rfl

theorem minList_cons_ne (d : Nat) (ds : List Nat) (h : ds ≠ []) :
    minList (d :: ds) = Nat.min d (minList ds) := by
  cases ds with
  | nil => exact absurd rfl h
  | cons e es => rfl

theorem minList_le_of_mem : ∀ (ds : List Nat) (x : Nat), x ∈ ds → minList ds ≤ x
  | [], _, hx => by simp at hx
  | [d], x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact Nat.le_refl _
  | d :: e :: ds, x, hx => by
    rw [minList_cons_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst h; exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (minList_le_of_mem (e :: ds) x h)

theorem minList_mem : ∀ (ds : List Nat), ds ≠ [] → minList ds ∈ ds
  | [], h => absurd rfl h
  | [_], _ => List.mem_singleton.mpr rfl
  | d :: e :: ds, _ => by
    rw [minList_cons_cons]
    by_cases h : d ≤ minList (e :: ds)
    · simp only [Nat.min_eq_left h]; exact List.mem_cons_self
    · simp only [Nat.min_eq_right (Nat.le_of_not_ge h)]
      exact List.mem_cons_of_mem _ (minList_mem (e :: ds) (by simp))

theorem minList_append : ∀ (xs ys : List Nat), xs ≠ [] → ys ≠ [] →
    minList (xs ++ ys) = Nat.min (minList xs) (minList ys)
  | [], _, hx, _ => absurd rfl hx
  | [_], [], _, hy => absurd rfl hy
  | [x], y :: ys, _, _ => by
    show minList (x :: y :: ys) = Nat.min (minList [x]) (minList (y :: ys))
    rw [minList_cons_cons, minList_single]
  | x :: y :: xs, ys, _, hy => by
    have ih := minList_append (y :: xs) ys (by simp) hy
    show minList (x :: ((y :: xs) ++ ys)) = Nat.min (minList (x :: y :: xs)) (minList ys)
    rw [minList_cons_ne x _ (by simp), minList_cons_cons, ih]
    simp only [Nat.min_def]
    repeat (first | split | omega | rfl)

theorem shardDeadlines_ne_nil (origin : Nat) (s : ShardAdvance) (rest : List ShardAdvance) :
    shardDeadlines origin (s :: rest) ≠ [] := by
  simp [shardDeadlines]

/-! ### T19.1 — Inductive k-Shard Path Joint-Deadline Soundness & Retired-Key Non-Corruptibility -/

/-- The inductive accumulator equals the minimum of all per-shard unbonding deadlines. -/
theorem T19_1_accumulator_eq_min_of_all_shard_deadlines (origin : Nat) (shards : List ShardAdvance) :
    accumDeadline (shardDeadlines origin shards) = pathJointDeadline origin shards := rfl

/-- D_path is bounded by every per-shard unbonding deadline on the path. -/
theorem T19_1_path_deadline_le_every_shard_deadline (origin : Nat) (shards : List ShardAdvance)
    (d : Nat) (hd : d ∈ shardDeadlines origin shards) :
    pathJointDeadline origin shards ≤ d :=
  minList_le_of_mem _ _ hd

/-- D_path is attained by some shard on a non-empty path. -/
theorem T19_1_path_deadline_attained (origin : Nat) (s : ShardAdvance) (rest : List ShardAdvance) :
    pathJointDeadline origin (s :: rest) ∈ shardDeadlines origin (s :: rest) := by
  simp only [pathJointDeadline, accumDeadline, shardDeadlines]
  exact minList_mem _ (by simp)

/-- Soundness: an accepted path satisfies every AC-19 invariant. -/
theorem T19_1_path_joint_deadline_soundness
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (shards : List ShardAdvance)
    (hops : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool)
    (hok : transitiveShardBridgeOk policyB3 pol currentEpoch shards hops ps wsAllowed = true) :
    pathWellFormed shards hops ps = true ∧
    shardIdsDistinct shards = true ∧
    hopChainContinuous hops = true ∧
    allShardsLocalOk pol currentEpoch shards wsAllowed = true ∧
    hops.all (fun h => h.labelConsistent) = true ∧
    hops.all (fun h => h.receiptVerified) = true ∧
    hops.all hopQuorumCertified = true ∧
    hops.all (fun h => h.nonEquivocation) = true ∧
    hops.all (fun h => !h.signerSlashed) = true ∧
    allHopsBindAnchors shards hops = true ∧
    pathSealCommits shards hops ps = true ∧
    originLive shards hops = true ∧
    pathSealOrdered currentEpoch shards hops ps = true ∧
    pathSealWithinDeadline shards hops ps = true ∧
    allRetiredHopsSafe ps shards hops = true := by
  simp only [transitiveShardBridgeOk, policyB3, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, pathWellFormed] at hok
  obtain ⟨hA, h5⟩ := hok
  obtain ⟨hB, hA4⟩ := hA
  obtain ⟨hC, hA2⟩ := hB
  obtain ⟨hD, hA1⟩ := hC
  obtain ⟨hE, hloc⟩ := hD
  obtain ⟨hW, hchain⟩ := hE
  obtain ⟨hW2, hid⟩ := hW
  obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hW2
  obtain ⟨⟨⟨hv, hq⟩, hne⟩, hsl⟩ := hA2
  obtain ⟨hbind, hcommit⟩ := hA4
  obtain ⟨⟨⟨hlive, hord⟩, hdl⟩, hret⟩ := h5
  refine ⟨?_, hid, hchain, hloc, hA1, hv, hq, hne, hsl, hbind, hcommit, hlive, hord, hdl, hret⟩
  simp [pathWellFormed, hw1, hw2, hw3]

/-- An accepted path keeps the path seal within every shard's own unbonding deadline. -/
theorem T19_1_accepted_path_within_every_shard_deadline
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (shards : List ShardAdvance)
    (h0 : BridgeHop) (hs : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool)
    (hok : transitiveShardBridgeOk policyB3 pol currentEpoch shards (h0 :: hs) ps wsAllowed = true)
    (d : Nat) (hd : d ∈ shardDeadlines h0.originEpoch shards) :
    ps.pathSealEpoch ≤ d := by
  have hs' := T19_1_path_joint_deadline_soundness pol currentEpoch shards (h0 :: hs) ps wsAllowed hok
  have hdl := hs'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [pathSealWithinDeadline, decide_eq_true_eq] at hdl
  exact Nat.le_trans hdl (T19_1_path_deadline_le_every_shard_deadline _ _ _ hd)

/-- A path seal later than any shard's unbonding deadline is rejected. -/
theorem T19_1_path_deadline_exceeded_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (shards : List ShardAdvance)
    (h0 : BridgeHop) (hs : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool)
    (d : Nat) (hd : d ∈ shardDeadlines h0.originEpoch shards) (hlate : ps.pathSealEpoch > d) :
    transitiveShardBridgeOk policyB3 pol currentEpoch shards (h0 :: hs) ps wsAllowed = false := by
  cases h : transitiveShardBridgeOk policyB3 pol currentEpoch shards (h0 :: hs) ps wsAllowed
  · rfl
  · exfalso
    have := T19_1_accepted_path_within_every_shard_deadline pol currentEpoch shards h0 hs ps wsAllowed h d hd
    omega

theorem retiredHopSafe_of_allRetiredHopsSafe (ps : PathSeal) :
    ∀ (shards : List ShardAdvance) (hops : List BridgeHop),
      allRetiredHopsSafe ps shards hops = true →
      ∀ (i : Nat) (src : ShardAdvance) (h : BridgeHop),
        shards[i]? = some src → hops[i]? = some h → retiredHopSafe ps src h = true := by
  intro shards
  induction shards with
  | nil =>
    intro hops _ i src h hsrc _
    simp at hsrc
  | cons src0 rest ih =>
    intro hops hall i src h hsrc hh
    cases hops with
    | nil => simp at hh
    | cons h0 hs =>
      simp only [allRetiredHopsSafe, Bool.and_eq_true] at hall
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsrc hh
        subst hsrc; subst hh
        exact hall.1
      | succ j =>
        simp only [List.getElem?_cons_succ] at hsrc hh
        exact ih hs hall.2 j src h hsrc hh

/-- Retired-key non-corruptibility: on an accepted path, every retired hop signer issued at or
    before retirement and the path seal lies within its source shard's unbonding window. -/
theorem T19_1_retired_hop_signer_non_corruptibility
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (shards : List ShardAdvance)
    (hops : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool)
    (hok : transitiveShardBridgeOk policyB3 pol currentEpoch shards hops ps wsAllowed = true)
    (i : Nat) (src : ShardAdvance) (h : BridgeHop)
    (hsrc : shards[i]? = some src) (hh : hops[i]? = some h) (hret : h.signerRetired = true) :
    h.issuedAtEpoch ≤ h.signerRetiredAtEpoch ∧
    ps.pathSealEpoch ≤ h.signerRetiredAtEpoch + src.unbondingFloor := by
  have hall := (T19_1_path_joint_deadline_soundness pol currentEpoch shards hops ps wsAllowed hok).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsafe := retiredHopSafe_of_allRetiredHopsSafe ps shards hops hall i src h hsrc hh
  simp only [retiredHopSafe, hret, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hsafe
  exact hsafe

/-- A retired signer of any hop that issued after retirement is rejected end to end. -/
theorem T19_1_retired_hop_signer_post_retirement_issuance_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (shards : List ShardAdvance)
    (hops : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool)
    (i : Nat) (src : ShardAdvance) (h : BridgeHop)
    (hsrc : shards[i]? = some src) (hh : hops[i]? = some h) (hret : h.signerRetired = true)
    (hlate : h.issuedAtEpoch > h.signerRetiredAtEpoch) :
    transitiveShardBridgeOk policyB3 pol currentEpoch shards hops ps wsAllowed = false := by
  cases hx : transitiveShardBridgeOk policyB3 pol currentEpoch shards hops ps wsAllowed
  · rfl
  · exfalso
    have := (T19_1_retired_hop_signer_non_corruptibility pol currentEpoch shards hops ps wsAllowed hx
      i src h hsrc hh hret).1
    omega

/-- A retired hop signer whose path seal lands after its source shard's unbonding window is rejected. -/
theorem T19_1_retired_hop_signer_post_unbonding_seal_rejected
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat) (shards : List ShardAdvance)
    (hops : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool)
    (i : Nat) (src : ShardAdvance) (h : BridgeHop)
    (hsrc : shards[i]? = some src) (hh : hops[i]? = some h) (hret : h.signerRetired = true)
    (hlate : ps.pathSealEpoch > h.signerRetiredAtEpoch + src.unbondingFloor) :
    transitiveShardBridgeOk policyB3 pol currentEpoch shards hops ps wsAllowed = false := by
  cases hx : transitiveShardBridgeOk policyB3 pol currentEpoch shards hops ps wsAllowed
  · rfl
  · exfalso
    have := (T19_1_retired_hop_signer_non_corruptibility pol currentEpoch shards hops ps wsAllowed hx
      i src h hsrc hh hret).2
    omega

/-- Endpoint-only deadline blindness: checking only the endpoint deadlines accepts a path whose
    intermediate shard has expired, while the inductive k-shard rule rejects it. -/
theorem T19_1_endpoint_only_deadline_blindness_counterexample :
    allShardsLocalOk witnessPol 6 blindPath true = true ∧
    endpointOnlyDeadline 3 blindPath = 7 ∧
    pathJointDeadline 3 blindPath = 4 ∧
    blindSeal.pathSealEpoch = 5 ∧
    blindSeal.pathSealEpoch ≤ endpointOnlyDeadline 3 blindPath ∧
    blindSeal.pathSealEpoch > pathJointDeadline 3 blindPath ∧
    transitiveShardBridgeOk policyB3 witnessPol 6 blindPath witnessHops blindSeal true = false ∧
    jointTransitiveShardBridgeCode policyB3 witnessPol 6 blindPath blindPath witnessHops witnessHops
      blindSeal blindSeal true = .pathJointUnbondingDeadlineExceeded := by
  decide

/-- A retired intermediate relay signer (hop 1) forging after retirement is rejected even though
    every shard-local AC-17 advance is accepted. -/
theorem T19_1_retired_intermediate_relay_forgery_counterexample :
    allShardsLocalOk witnessPol 6 witnessPath true = true ∧
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath
      [witnessHop0, { witnessHop1 with signerId := 7, signerRetired := true, signerRetiredAtEpoch := 2 }]
      witnessPathSeal true = false ∧
    jointTransitiveShardBridgeCode policyB3 witnessPol 6 witnessPath witnessPath
      [witnessHop0, { witnessHop1 with signerId := 7, signerRetired := true, signerRetiredAtEpoch := 2 }]
      [witnessHop0, { witnessHop1 with signerId := 7, signerRetired := true, signerRetiredAtEpoch := 2 }]
      witnessPathSeal witnessPathSeal true = .retiredHopSignerTransitiveForgery := by
  decide

/-! ### T19.2 — Cross-Verifier Transitive Path Noninterference & Sub-Path Concatenation Associativity -/

/-- Concatenating two deadline lists takes the minimum of the two sub-path deadlines. -/
theorem T19_2_subpath_concatenation_associativity (xs : List Nat) (y : Nat) (ys : List Nat)
    (hx : xs ≠ []) :
    minList (xs ++ (y :: ys)) = Nat.min (minList xs) (minList (y :: ys)) :=
  minList_append xs (y :: ys) hx (by simp)

/-- Concatenation of sub-path deadlines is associative. -/
theorem T19_2_concatenation_assoc (xs ys zs : List Nat) (hx : xs ≠ []) (hy : ys ≠ []) (hz : zs ≠ []) :
    Nat.min (minList (xs ++ ys)) (minList zs) =
      Nat.min (minList xs) (minList (ys ++ zs)) := by
  rw [minList_append xs ys hx hy, minList_append ys zs hy hz]
  simp only [Nat.min_def]
  repeat (first | split | omega | rfl)

/-- The deadline list of a path is the origin deadline followed by the deadlines of the remaining shards. -/
theorem shardDeadlines_cons (origin : Nat) (s : ShardAdvance) (rest : List ShardAdvance) :
    shardDeadlines origin (s :: rest) =
      (origin + s.unbondingFloor) :: rest.map (fun t => t.cert.newCheckpointEpoch + t.unbondingFloor) := rfl

/-- Path-level concatenation: splitting a path after its first shard, the suffix deadlines are the
    per-shard deadlines of shards 1..k-1, and D_path is the min of both parts. -/
theorem T19_2_path_deadline_split (origin : Nat) (s0 s1 : ShardAdvance) (rest : List ShardAdvance) :
    pathJointDeadline origin (s0 :: s1 :: rest) =
      Nat.min (origin + s0.unbondingFloor)
        (minList ((s1 :: rest).map (fun t => t.cert.newCheckpointEpoch + t.unbondingFloor))) := by
  simp only [pathJointDeadline, accumDeadline, shardDeadlines]
  exact minList_cons_cons _ _ _

/-- Cross-verifier noninterference: two verifiers with identical path views reach identical verdicts. -/
theorem T19_2_cross_verifier_deterministic_agreement
    (tp : TransitivePolicy) (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat)
    (shards : List ShardAdvance) (hops : List BridgeHop) (ps : PathSeal) (wsAllowed : Bool) :
    allowJointTransitiveShardBridge tp pol currentEpoch shards shards hops hops ps ps wsAllowed =
      transitiveShardBridgeOk tp pol currentEpoch shards hops ps wsAllowed := by
  simp [allowJointTransitiveShardBridge, pathViewsConsistent]

/-- Divergent path views are rejected fail-closed under the joint-consistency invariant. -/
theorem T19_2_divergent_path_views_rejected
    (tp : TransitivePolicy) (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat)
    (shardsA shardsB : List ShardAdvance) (hopsA hopsB : List BridgeHop)
    (sealA sealB : PathSeal) (wsAllowed : Bool)
    (hA3 : tp.enforceJointConsistency = true)
    (hdiv : pathViewsConsistent shardsA shardsB hopsA hopsB sealA sealB = false) :
    allowJointTransitiveShardBridge tp pol currentEpoch shardsA shardsB hopsA hopsB sealA sealB wsAllowed = false := by
  simp [allowJointTransitiveShardBridge, hA3, hdiv]

/-- Joint acceptance under B3 implies the two views agree and the path is accepted. -/
theorem T19_2_joint_acceptance_implies_view_agreement
    (pol : AdaptiveHorizonPolicy) (currentEpoch : Nat)
    (shardsA shardsB : List ShardAdvance) (hopsA hopsB : List BridgeHop)
    (sealA sealB : PathSeal) (wsAllowed : Bool)
    (hok : allowJointTransitiveShardBridge policyB3 pol currentEpoch shardsA shardsB hopsA hopsB sealA sealB wsAllowed = true) :
    pathViewsConsistent shardsA shardsB hopsA hopsB sealA sealB = true ∧
    transitiveShardBridgeOk policyB3 pol currentEpoch shardsA hopsA sealA wsAllowed = true := by
  simp only [allowJointTransitiveShardBridge, policyB3, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, pathWellFormed] at hok
  exact hok

/-- A broken transitive chain (intermediate hop relaying a different inbound digest) is rejected. -/
theorem T19_2_broken_hop_chain_counterexample :
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath
      [witnessHop0, { witnessHop1 with inboundDigest := 799 }] witnessPathSeal true = false ∧
    jointTransitiveShardBridgeCode policyB3 witnessPol 6 witnessPath witnessPath
      [witnessHop0, { witnessHop1 with inboundDigest := 799 }]
      [witnessHop0, { witnessHop1 with inboundDigest := 799 }]
      witnessPathSeal witnessPathSeal true = .transitiveHopChainBroken := by
  decide

/-- A non-inductive seal committing only the terminal hop digest is rejected. -/
theorem T19_2_non_inductive_path_seal_counterexample :
    jointTransitiveShardBridgeCode policyB3 witnessPol 6 witnessPath witnessPath witnessHops witnessHops
      { witnessPathSeal with sealedPathDigest := 702 } { witnessPathSeal with sealedPathDigest := 702 }
      true = .pathSealDigestMismatch := by
  decide

/-! ### T19.3 — Ablation Separation A1..A5 -/

def forgedA1Hops : List BridgeHop := [witnessHop0, { witnessHop1 with labelConsistent := false }]
def forgedA2Hops : List BridgeHop := [witnessHop0, { witnessHop1 with receiptVerified := false }]
def forgedA3Hops : List BridgeHop := [witnessHop0, { witnessHop1 with inboundDigest := 799 }]
def forgedA4Seal : PathSeal := { witnessPathSeal with sealedPathDigest := 702 }

/-- A1 separation: dropping hop label consistency admits a label-inconsistent relay. -/
theorem T19_3_ablation_A1_separation :
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath forgedA1Hops witnessPathSeal true = false ∧
    transitiveShardBridgeOk policyA1 witnessPol 6 witnessPath forgedA1Hops witnessPathSeal true = true := by
  decide

/-- A2 separation: dropping hop authorization admits an unverified intermediate hop. -/
theorem T19_3_ablation_A2_separation :
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath forgedA2Hops witnessPathSeal true = false ∧
    transitiveShardBridgeOk policyA2 witnessPol 6 witnessPath forgedA2Hops witnessPathSeal true = true := by
  decide

/-- A3 separation: dropping joint consistency admits a broken transitive hop chain. -/
theorem T19_3_ablation_A3_separation :
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath forgedA3Hops witnessPathSeal true = false ∧
    transitiveShardBridgeOk policyA3 witnessPol 6 witnessPath forgedA3Hops witnessPathSeal true = true := by
  decide

/-- A4 separation: dropping binding admits a non-inductive path seal. -/
theorem T19_3_ablation_A4_separation :
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath witnessHops forgedA4Seal true = false ∧
    transitiveShardBridgeOk policyA4 witnessPol 6 witnessPath witnessHops forgedA4Seal true = true := by
  decide

/-- A5 separation: dropping freshness admits the endpoint-blind intermediate expiry and a retired
    intermediate relay signer. -/
theorem T19_3_ablation_A5_separation :
    transitiveShardBridgeOk policyB3 witnessPol 6 blindPath witnessHops blindSeal true = false ∧
    transitiveShardBridgeOk policyA5 witnessPol 6 blindPath witnessHops blindSeal true = true ∧
    transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath
      [witnessHop0, { witnessHop1 with signerId := 7, signerRetired := true, signerRetiredAtEpoch := 2 }]
      witnessPathSeal true = false ∧
    transitiveShardBridgeOk policyA5 witnessPol 6 witnessPath
      [witnessHop0, { witnessHop1 with signerId := 7, signerRetired := true, signerRetiredAtEpoch := 2 }]
      witnessPathSeal true = true := by
  decide

/-- Dropping any one of the five invariant classes admits at least one forgery rejected by B3. -/
theorem T19_3_each_ablation_admits_forgery :
    (transitiveShardBridgeOk policyA1 witnessPol 6 witnessPath forgedA1Hops witnessPathSeal true = true ∧
      transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath forgedA1Hops witnessPathSeal true = false) ∧
    (transitiveShardBridgeOk policyA2 witnessPol 6 witnessPath forgedA2Hops witnessPathSeal true = true ∧
      transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath forgedA2Hops witnessPathSeal true = false) ∧
    (transitiveShardBridgeOk policyA3 witnessPol 6 witnessPath forgedA3Hops witnessPathSeal true = true ∧
      transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath forgedA3Hops witnessPathSeal true = false) ∧
    (transitiveShardBridgeOk policyA4 witnessPol 6 witnessPath witnessHops forgedA4Seal true = true ∧
      transitiveShardBridgeOk policyB3 witnessPol 6 witnessPath witnessHops forgedA4Seal true = false) ∧
    (transitiveShardBridgeOk policyA5 witnessPol 6 blindPath witnessHops blindSeal true = true ∧
      transitiveShardBridgeOk policyB3 witnessPol 6 blindPath witnessHops blindSeal true = false) := by
  decide

/-- Linear seal cost: a k-shard path needs k-1 adjacent hops and one path seal, versus
    k * (k - 1) / 2 all-pairs seals. -/
def adjacentHopCount (k : Nat) : Nat := k - 1
def allPairsSealCount (k : Nat) : Nat := k * (k - 1) / 2

theorem T19_3_linear_composition_beats_all_pairs (k : Nat) (hk : k ≥ 4) :
    adjacentHopCount k < allPairsSealCount k := by
  unfold adjacentHopCount allPairsSealCount
  have h1 : k * (k - 1) ≥ 4 * (k - 1) := Nat.mul_le_mul_right _ hk
  have h2 : 2 * (k - 1) ≤ k * (k - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc 2 * (k - 1) * 2 = 4 * (k - 1) := by omega
      _ ≤ k * (k - 1) := h1
  omega

end AC.TransitiveShardBridge
