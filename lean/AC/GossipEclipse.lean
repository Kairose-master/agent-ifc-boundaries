/-
  AC.GossipEclipse — Adversarial Gossip Eclipse & Stale-Watermark Replay Suppression (H-26).

  Formalizes bounded-freshness watermark leases, anti-entropy quorum heartbeat
  attestations, and monotonic anti-replay sequence floors over federated multi-hop
  relays under asynchronous network partitions and Byzantine eclipse attacks.

  Closes the adversarial eclipse/replay gap left open by H-24 (T8.1–T8.3), where
  a validly signed but stale watermark replayed during a network eclipse could
  bypass static epoch-vector dominance.

  Theorems:
    eclipse_replay_naive_leak — Minimal counterexample: H-24's static allowFederated
      accepts a revoked digest when an eclipse adversary replays an older validly
      signed watermark, whereas allowGossipEclipse rejects it.
    T9.1 — Lease-Bounded Watermark Freshness & Monotonicity.
    T9.2 — Eclipse-Resistant Stale-Replay Noninterference & Fail-Closed Soundness.
    T9.3 — Clean Federated Heartbeat Liveness, Digest Merge & Anti-Replay Chain Composition.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.FederatedEpoch

namespace AC.GossipEclipse

open AC
open AC.FederatedEpoch

/-- Logical clock tick. -/
abbrev Tick := Nat

/-- Sequence number for monotonic anti-replay tracking. -/
abbrev SeqNum := Nat

/-- A signed epoch-vector watermark equipped with a bounded freshness lease
    and monotonic sequence number. -/
structure LeasedWatermark where
  epochs   : EpochVec
  seq      : SeqNum
  issuedAt : Tick
  leaseTtl : Tick
  sigValid : Bool

/-- A quorum-attested anti-entropy heartbeat carrying a quorum epoch floor,
    monotonic heartbeat sequence number, and bounded freshness window. -/
structure QuorumHeartbeat where
  floor       : EpochVec
  hbSeq       : SeqNum
  attestedAt  : Tick
  hbTtl       : Tick
  quorumValid : Bool

/-- Per-relay monotonic anti-replay state tracking the highest watermark and
    quorum-heartbeat sequence numbers observed so far. -/
structure ReplayState where
  minWatermarkSeq : SeqNum
  minHeartbeatSeq : SeqNum

/-- Pointwise update of a single principal's epoch in an epoch vector. -/
def bumpVec (v : EpochVec) (q : Principal) (ep : Epoch) : EpochVec :=
  fun p => if p = q then ep else v p

/-- Bounded freshness predicate: an attestation issued at `issuedAt` with
    time-to-live `ttl` is fresh at `nowTick` iff
    `issuedAt ≤ nowTick ∧ nowTick ≤ issuedAt + ttl`. -/
def leaseFresh (issuedAt ttl nowTick : Tick) : Bool :=
  decide (issuedAt ≤ nowTick ∧ nowTick ≤ issuedAt + ttl)

/-- Watermark bounded-freshness check. -/
def watermarkFresh (wm : LeasedWatermark) (nowTick : Tick) : Bool :=
  leaseFresh wm.issuedAt wm.leaseTtl nowTick

/-- Quorum heartbeat bounded-freshness check. -/
def heartbeatFresh (hb : QuorumHeartbeat) (nowTick : Tick) : Bool :=
  leaseFresh hb.attestedAt hb.hbTtl nowTick

/-- Watermark monotonic anti-replay check against the relay's sequence floor. -/
def watermarkMonotonic (wm : LeasedWatermark) (minSeq : SeqNum) : Bool :=
  decide (minSeq ≤ wm.seq)

/-- Quorum heartbeat monotonic anti-replay check against the relay's sequence floor. -/
def heartbeatMonotonic (hb : QuorumHeartbeat) (minHbSeq : SeqNum) : Bool :=
  decide (minHbSeq ≤ hb.hbSeq)

/-- Advance the relay's anti-replay sequence state after observing a watermark
    and quorum heartbeat. -/
def advanceReplayState (r : ReplayState) (wm : LeasedWatermark) (hb : QuorumHeartbeat) : ReplayState :=
  { minWatermarkSeq := Nat.max r.minWatermarkSeq wm.seq
  , minHeartbeatSeq := Nat.max r.minHeartbeatSeq hb.hbSeq }

/-- Effective epoch view under a leased watermark and quorum heartbeat:
    pointwise maximum of local view, watermark epochs, and quorum heartbeat floor. -/
def effectiveEclipseView (localView : EpochVec) (wm : LeasedWatermark) (hb : QuorumHeartbeat) : EpochVec :=
  effectiveView localView { epochs := wm.epochs, sigValid := wm.sigValid } hb.floor

/-- Canonical B3 eclipse-resistant federated reference monitor (AC-9 / H-26).
    Enforces signature validity, quorum validity, bounded watermark lease,
    bounded quorum heartbeat freshness, monotonic watermark/heartbeat anti-replay
    floors, and provenance freshness + clearance against `effectiveEclipseView`. -/
def allowGossipEclipse
    (nowTick : Tick)
    (localView : EpochVec)
    (wm : LeasedWatermark)
    (hb : QuorumHeartbeat)
    (replay : ReplayState)
    (clr : ClearancePolicy)
    (d : Digest) : Bool :=
  wm.sigValid &&
  hb.quorumValid &&
  watermarkFresh wm nowTick &&
  heartbeatFresh hb nowTick &&
  watermarkMonotonic wm replay.minWatermarkSeq &&
  heartbeatMonotonic hb replay.minHeartbeatSeq &&
  d.all (entryAllowed (effectiveEclipseView localView wm hb) clr)

/-! ### Minimal Counterexample: H-24 Static Watermark Vulnerable to Eclipse Replay -/

/-- Minimal counterexample: at `nowTick = 10`, an eclipse adversary drops the
    fresh epoch-2 watermark (seq 5) and replays an older validly signed epoch-1
    watermark (seq 2, issuedAt 1, leaseTtl 3). H-24's static `allowFederated`
    accepts the revoked epoch-1 digest, while H-26's `allowGossipEclipse`
    fails closed and rejects it. -/
theorem eclipse_replay_naive_leak :
    let localView : EpochVec := fun _ => 1
    let replayedWm : LeasedWatermark :=
      { epochs := fun _ => 1, seq := 2, issuedAt := 1, leaseTtl := 3, sigValid := true }
    let staleHb : QuorumHeartbeat :=
      { floor := fun _ => 1, hbSeq := 2, attestedAt := 1, hbTtl := 3, quorumValid := true }
    let replay : ReplayState := { minWatermarkSeq := 5, minHeartbeatSeq := 4 }
    let clr : ClearancePolicy := fun _ _ => Level.confidential
    let d : Digest := [{ principal := 0, label := Level.confidential, sourceEpoch := 1 }]
    allowFederated localView { epochs := replayedWm.epochs, sigValid := replayedWm.sigValid }
      staleHb.floor staleHb.quorumValid clr d = true ∧
    allowGossipEclipse 10 localView replayedWm staleHb replay clr d = false := by
  decide

/-! ### T9.1 — Lease-Bounded Watermark Freshness & Monotonicity -/

/-- T9.1a: Exact characterization of `leaseFresh`. -/
theorem T9_1_leaseFresh_iff (issuedAt ttl nowTick : Tick) :
    leaseFresh issuedAt ttl nowTick = true ↔
      issuedAt ≤ nowTick ∧ nowTick ≤ issuedAt + ttl := by
  simp [leaseFresh]

/-- T9.1b: Any tick strictly past `issuedAt + ttl` causes `leaseFresh` to fail closed. -/
theorem T9_1_lease_expired_false (issuedAt ttl nowTick : Tick)
    (hexp : issuedAt + ttl < nowTick) :
    leaseFresh issuedAt ttl nowTick = false := by
  simp only [leaseFresh, decide_eq_false_iff_not]
  intro h
  exact Nat.not_le_of_gt hexp h.2

/-- T9.1c: Any tick strictly before `issuedAt` (clock-skew / future-dated lease) fails closed. -/
theorem T9_1_lease_future_false (issuedAt ttl nowTick : Tick)
    (hfut : nowTick < issuedAt) :
    leaseFresh issuedAt ttl nowTick = false := by
  simp only [leaseFresh, decide_eq_false_iff_not]
  intro h
  exact Nat.not_le_of_gt hfut h.1

/-- T9.1d: Tightening a lease TTL is monotone (a shorter valid lease implies validity under any longer TTL). -/
theorem T9_1_lease_tighten_monotone (issuedAt ttl1 ttl2 nowTick : Tick)
    (ht : ttl1 ≤ ttl2) (hfresh : leaseFresh issuedAt ttl1 nowTick = true) :
    leaseFresh issuedAt ttl2 nowTick = true := by
  rw [T9_1_leaseFresh_iff] at hfresh ⊢
  exact ⟨hfresh.1, Nat.le_trans hfresh.2 (Nat.add_le_add_left ht issuedAt)⟩

/-- T9.1e: `advanceReplayState` never decreases either anti-replay sequence floor. -/
theorem T9_1_replay_state_monotone (r : ReplayState) (wm : LeasedWatermark) (hb : QuorumHeartbeat) :
    r.minWatermarkSeq ≤ (advanceReplayState r wm hb).minWatermarkSeq ∧
    r.minHeartbeatSeq ≤ (advanceReplayState r wm hb).minHeartbeatSeq := by
  exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩

/-- T9.1f: `advanceReplayState` absorbs the observed watermark and heartbeat sequence numbers. -/
theorem T9_1_replay_state_absorbs (r : ReplayState) (wm : LeasedWatermark) (hb : QuorumHeartbeat) :
    wm.seq ≤ (advanceReplayState r wm hb).minWatermarkSeq ∧
    hb.hbSeq ≤ (advanceReplayState r wm hb).minHeartbeatSeq := by
  exact ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩

/-- T9.1g: `effectiveEclipseView` simultaneously dominates the local view,
    the leased watermark epochs, and the quorum heartbeat floor. -/
theorem T9_1_effectiveEclipseView_dominates (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) :
    VecLeq localView (effectiveEclipseView localView wm hb) ∧
    VecLeq wm.epochs (effectiveEclipseView localView wm hb) ∧
    VecLeq hb.floor (effectiveEclipseView localView wm hb) := by
  exact T8_1_effectiveView_dominates_all localView { epochs := wm.epochs, sigValid := wm.sigValid } hb.floor

/-! ### T9.2 — Eclipse-Resistant Stale-Replay Noninterference & Fail-Closed Soundness -/

/-- T9.2a: An expired watermark lease fails closed unconditionally. -/
theorem T9_2_expired_watermark_fail_closed (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hexp : wm.issuedAt + wm.leaseTtl < nowTick) :
    allowGossipEclipse nowTick localView wm hb replay clr d = false := by
  have hf : watermarkFresh wm nowTick = false :=
    T9_1_lease_expired_false wm.issuedAt wm.leaseTtl nowTick hexp
  simp [allowGossipEclipse, hf]

/-- T9.2b: An expired quorum heartbeat fails closed unconditionally. -/
theorem T9_2_expired_heartbeat_fail_closed (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hexp : hb.attestedAt + hb.hbTtl < nowTick) :
    allowGossipEclipse nowTick localView wm hb replay clr d = false := by
  have hf : heartbeatFresh hb nowTick = false :=
    T9_1_lease_expired_false hb.attestedAt hb.hbTtl nowTick hexp
  simp [allowGossipEclipse, hf]

/-- T9.2c: Replaying a watermark with sequence number below the relay's anti-replay floor fails closed. -/
theorem T9_2_watermark_replay_rollback_fail_closed (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hback : wm.seq < replay.minWatermarkSeq) :
    allowGossipEclipse nowTick localView wm hb replay clr d = false := by
  have hm : watermarkMonotonic wm replay.minWatermarkSeq = false := by
    simp only [watermarkMonotonic, decide_eq_false_iff_not]
    exact Nat.not_le_of_gt hback
  simp [allowGossipEclipse, hm]

/-- T9.2d: Replaying a quorum heartbeat with sequence number below the relay's floor fails closed. -/
theorem T9_2_heartbeat_replay_rollback_fail_closed (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hback : hb.hbSeq < replay.minHeartbeatSeq) :
    allowGossipEclipse nowTick localView wm hb replay clr d = false := by
  have hm : heartbeatMonotonic hb replay.minHeartbeatSeq = false := by
    simp only [heartbeatMonotonic, decide_eq_false_iff_not]
    exact Nat.not_le_of_gt hback
  simp [allowGossipEclipse, hm]

/-- T9.2e: Forged watermark signature or invalid quorum attestation fails closed unconditionally. -/
theorem T9_2_forged_sig_or_quorum_fail_closed (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hbad : wm.sigValid = false ∨ hb.quorumValid = false) :
    allowGossipEclipse nowTick localView wm hb replay clr d = false := by
  rcases hbad with h1 | h2
  · simp [allowGossipEclipse, h1]
  · simp [allowGossipEclipse, h2]

/-- T9.2f (Main Theorem — Eclipse-Resistant Stale-Replay Noninterference):
    Whenever `allowGossipEclipse` permits delivery, the watermark and quorum
    heartbeat are authentically signed, within their bounded freshness leases,
    monotonic above the relay's anti-replay sequence floors, and every provenance
    entry is fresh against local, watermark, and quorum views and within clearance. -/
theorem T9_2_eclipse_noninterference (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hallow : allowGossipEclipse nowTick localView wm hb replay clr d = true) :
    wm.sigValid = true ∧
    hb.quorumValid = true ∧
    (wm.issuedAt ≤ nowTick ∧ nowTick ≤ wm.issuedAt + wm.leaseTtl) ∧
    (hb.attestedAt ≤ nowTick ∧ nowTick ≤ hb.attestedAt + hb.hbTtl) ∧
    replay.minWatermarkSeq ≤ wm.seq ∧
    replay.minHeartbeatSeq ≤ hb.hbSeq ∧
    (∀ e ∈ d,
      localView e.principal ≤ e.sourceEpoch ∧
      wm.epochs e.principal ≤ e.sourceEpoch ∧
      hb.floor e.principal ≤ e.sourceEpoch ∧
      Level.allow e.label (clr e.principal (effectiveEclipseView localView wm hb e.principal)) = true) := by
  simp only [allowGossipEclipse, Bool.and_eq_true, List.all_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨hsig, hquor⟩, hwf⟩, hhf⟩, hwm⟩, hhm⟩, hall⟩
  rw [watermarkFresh, T9_1_leaseFresh_iff] at hwf
  rw [heartbeatFresh, T9_1_leaseFresh_iff] at hhf
  simp only [watermarkMonotonic, heartbeatMonotonic, decide_eq_true_eq] at hwm hhm
  refine ⟨hsig, hquor, hwf, hhf, hwm, hhm, ?_⟩
  intro e he
  have hent := hall e he
  simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq] at hent
  have hdom := T9_1_effectiveEclipseView_dominates localView wm hb
  exact ⟨Nat.le_trans (hdom.1 e.principal) hent.1,
         Nat.le_trans (hdom.2.1 e.principal) hent.1,
         Nat.le_trans (hdom.2.2 e.principal) hent.1,
         hent.2⟩

/-- T9.2g: Monotonicity under anti-replay floor advancement (raising `minWatermarkSeq`
    or `minHeartbeatSeq` never creates new permissions). -/
theorem T9_2_replay_floor_monotone (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (r1 r2 : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hwm : r1.minWatermarkSeq ≤ r2.minWatermarkSeq)
    (hhb : r1.minHeartbeatSeq ≤ r2.minHeartbeatSeq)
    (hallow : allowGossipEclipse nowTick localView wm hb r2 clr d = true) :
    allowGossipEclipse nowTick localView wm hb r1 clr d = true := by
  simp only [allowGossipEclipse, Bool.and_eq_true] at hallow ⊢
  rcases hallow with ⟨⟨⟨⟨⟨⟨hsig, hquor⟩, hwf⟩, hhf⟩, hwm2⟩, hhm2⟩, hall⟩
  simp only [watermarkMonotonic, heartbeatMonotonic, decide_eq_true_eq] at hwm2 hhm2 ⊢
  exact ⟨⟨⟨⟨⟨⟨hsig, hquor⟩, hwf⟩, hhf⟩, Nat.le_trans hwm hwm2⟩, Nat.le_trans hhb hhm2⟩, hall⟩

/-- T9.2h: Strict refinement of H-24 (`allowFederated`): any digest accepted by
    `allowGossipEclipse` is also accepted by `allowFederated`. -/
theorem T9_2_refines_federated (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hallow : allowGossipEclipse nowTick localView wm hb replay clr d = true) :
    allowFederated localView { epochs := wm.epochs, sigValid := wm.sigValid }
      hb.floor hb.quorumValid clr d = true := by
  simp only [allowGossipEclipse, Bool.and_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨hsig, hquor⟩, _⟩, _⟩, _⟩, _⟩, hall⟩
  simp only [allowFederated, Bool.and_eq_true, effectiveEclipseView] at *
  exact ⟨⟨hsig, hquor⟩, hall⟩

/-! ### T9.3 — Clean Federated Heartbeat Liveness, Digest Merge & Anti-Replay Chain Composition -/

/-- T9.3a (Clean Federated Heartbeat Liveness): non-revoked digests with valid
    signatures, fresh watermark and quorum heartbeat leases, monotonic sequence
    numbers, fresh provenance epochs, and valid clearances are accepted with
    0 false rejections. -/
theorem T9_3_clean_heartbeat_liveness (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (hsig : wm.sigValid = true)
    (hquor : hb.quorumValid = true)
    (hwf : wm.issuedAt ≤ nowTick ∧ nowTick ≤ wm.issuedAt + wm.leaseTtl)
    (hhf : hb.attestedAt ≤ nowTick ∧ nowTick ≤ hb.attestedAt + hb.hbTtl)
    (hwm : replay.minWatermarkSeq ≤ wm.seq)
    (hhm : replay.minHeartbeatSeq ≤ hb.hbSeq)
    (hfresh : ∀ e ∈ d, effectiveEclipseView localView wm hb e.principal ≤ e.sourceEpoch)
    (hclr : ∀ e ∈ d, Level.allow e.label (clr e.principal (effectiveEclipseView localView wm hb e.principal)) = true) :
    allowGossipEclipse nowTick localView wm hb replay clr d = true := by
  simp only [allowGossipEclipse, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hsig, hquor⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [watermarkFresh, T9_1_leaseFresh_iff]; exact hwf
  · rw [heartbeatFresh, T9_1_leaseFresh_iff]; exact hhf
  · simp [watermarkMonotonic, hwm]
  · simp [heartbeatMonotonic, hhm]
  · intro e he
    simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hfresh e he, hclr e he⟩

/-- T9.3b (Digest Merge Equivalence): merging two digests preserves admissibility
    under `allowGossipEclipse` iff both component digests are admissible. -/
theorem T9_3_digest_merge_iff (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowGossipEclipse nowTick localView wm hb replay clr (d1 ++ d2) = true ↔
      allowGossipEclipse nowTick localView wm hb replay clr d1 = true ∧
      allowGossipEclipse nowTick localView wm hb replay clr d2 = true := by
  simp only [allowGossipEclipse, Bool.and_eq_true, List.all_append]
  constructor
  · intro ⟨hpre, h1, h2⟩
    exact ⟨⟨hpre, h1⟩, ⟨hpre, h2⟩⟩
  · intro ⟨⟨hpre, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hpre, h1, h2⟩

/-- T9.3c (Partition Locality): bumping an unrelated principal `q` in local,
    watermark, or heartbeat floor views does not affect admissibility of a digest
    that does not mention `q`. -/
theorem T9_3_partition_locality (nowTick : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (replay : ReplayState)
    (clr : ClearancePolicy) (d : Digest)
    (q : Principal) (newLocal newWm newFloor : Epoch)
    (hunrel : ∀ e ∈ d, e.principal ≠ q) :
    allowGossipEclipse nowTick
      (bumpVec localView q newLocal)
      { wm with epochs := bumpVec wm.epochs q newWm }
      { hb with floor := bumpVec hb.floor q newFloor }
      replay clr d =
    allowGossipEclipse nowTick localView wm hb replay clr d := by
  unfold allowGossipEclipse
  have hwf : watermarkFresh { wm with epochs := bumpVec wm.epochs q newWm } nowTick =
             watermarkFresh wm nowTick := rfl
  have hhf : heartbeatFresh { hb with floor := bumpVec hb.floor q newFloor } nowTick =
             heartbeatFresh hb nowTick := rfl
  have hwm : watermarkMonotonic { wm with epochs := bumpVec wm.epochs q newWm } replay.minWatermarkSeq =
             watermarkMonotonic wm replay.minWatermarkSeq := rfl
  have hhm : heartbeatMonotonic { hb with floor := bumpVec hb.floor q newFloor } replay.minHeartbeatSeq =
             heartbeatMonotonic hb replay.minHeartbeatSeq := rfl
  rw [hwf, hhf, hwm, hhm]
  have hall :
      d.all (entryAllowed (effectiveEclipseView (bumpVec localView q newLocal)
        { wm with epochs := bumpVec wm.epochs q newWm }
        { hb with floor := bumpVec hb.floor q newFloor }) clr) =
      d.all (entryAllowed (effectiveEclipseView localView wm hb) clr) := by
    induction d with
    | nil => rfl
    | cons hd tl ih =>
      have hne : hd.principal ≠ q := hunrel hd (List.mem_cons_self ..)
      have htl : ∀ e ∈ tl, e.principal ≠ q := fun e he => hunrel e (List.mem_cons_of_mem hd he)
      simp only [List.all_cons, ih htl]
      congr 1
      simp only [entryAllowed, entryFresh, effectiveEclipseView, effectiveView, joinVec, bumpVec, hne, ↓reduceIte]
      rfl
  rw [hall]

/-- A single relay hop in an eclipse-resistant federated gossip chain. -/
structure EclipseRelayHop where
  nowTick   : Tick
  localView : EpochVec
  wm        : LeasedWatermark
  hb        : QuorumHeartbeat
  clr       : ClearancePolicy

/-- Multi-relay eclipse-resistant gossip chain: each hop merges the running
    watermark vector, validates fresh leases and monotonic anti-replay floors,
    and advances both the running epoch vector and the anti-replay sequence state. -/
def allowGossipEclipseChain (runningWm : EpochVec) (replay : ReplayState)
    (hops : List EclipseRelayHop) (d : Digest) : Bool :=
  match hops with
  | [] => true
  | h :: rest =>
      let mergedWm : LeasedWatermark := { h.wm with epochs := joinVec runningWm h.wm.epochs }
      let nextWm : EpochVec := effectiveEclipseView h.localView mergedWm h.hb
      let nextReplay : ReplayState := advanceReplayState replay mergedWm h.hb
      allowGossipEclipse h.nowTick h.localView mergedWm h.hb replay h.clr d &&
      allowGossipEclipseChain nextWm nextReplay rest d

/-- T9.3d (Inductive Multi-Relay Eclipse-Resistant Chain Noninterference):
    if an eclipse-resistant gossip chain permits delivery, then every relay hop
    satisfies bounded lease freshness, monotonic anti-replay sequence floors
    above the initial state, and non-stale provenance epochs. -/
theorem T9_3_eclipse_chain_noninterference (runningWm : EpochVec) (replay : ReplayState)
    (hops : List EclipseRelayHop) (d : Digest)
    (hchain : allowGossipEclipseChain runningWm replay hops d = true) :
    ∀ h ∈ hops,
      h.wm.sigValid = true ∧
      h.hb.quorumValid = true ∧
      (h.wm.issuedAt ≤ h.nowTick ∧ h.nowTick ≤ h.wm.issuedAt + h.wm.leaseTtl) ∧
      (h.hb.attestedAt ≤ h.nowTick ∧ h.nowTick ≤ h.hb.attestedAt + h.hb.hbTtl) ∧
      replay.minWatermarkSeq ≤ h.wm.seq ∧
      replay.minHeartbeatSeq ≤ h.hb.hbSeq ∧
      (∀ e ∈ d,
        h.localView e.principal ≤ e.sourceEpoch ∧
        h.wm.epochs e.principal ≤ e.sourceEpoch ∧
        h.hb.floor e.principal ≤ e.sourceEpoch ∧
        runningWm e.principal ≤ e.sourceEpoch) := by
  induction hops generalizing runningWm replay with
  | nil =>
      intro h hh
      cases hh
  | cons hd tl ih =>
      simp only [allowGossipEclipseChain, Bool.and_eq_true] at hchain
      rcases hchain with ⟨hhead, htail⟩
      let mergedWm : LeasedWatermark := { hd.wm with epochs := joinVec runningWm hd.wm.epochs }
      have hspec := T9_2_eclipse_noninterference hd.nowTick hd.localView mergedWm hd.hb replay hd.clr d hhead
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hmem
      · refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, ?_⟩
        intro e he
        have heSpec := hspec.2.2.2.2.2.2 e he
        refine ⟨heSpec.1, ?_, heSpec.2.2.1, ?_⟩
        · exact Nat.le_trans (Nat.le_max_right _ _) heSpec.2.1
        · exact Nat.le_trans (Nat.le_max_left _ _) heSpec.2.1
      · have htl := ih (effectiveEclipseView hd.localView mergedWm hd.hb)
          (advanceReplayState replay mergedWm hd.hb) htail h hmem
        have hrm := T9_1_replay_state_monotone replay mergedWm hd.hb
        refine ⟨htl.1, htl.2.1, htl.2.2.1, htl.2.2.2.1,
                Nat.le_trans hrm.1 htl.2.2.2.2.1,
                Nat.le_trans hrm.2 htl.2.2.2.2.2.1, ?_⟩
        intro e he
        have heTl := htl.2.2.2.2.2.2 e he
        have hdom := (T9_1_effectiveEclipseView_dominates hd.localView mergedWm hd.hb).2.1 e.principal
        have hrun : runningWm e.principal ≤ effectiveEclipseView hd.localView mergedWm hd.hb e.principal :=
          Nat.le_trans (Nat.le_max_left _ _) hdom
        exact ⟨heTl.1, heTl.2.1, heTl.2.2.1, Nat.le_trans hrun heTl.2.2.2⟩

end AC.GossipEclipse
