/-
  AC.ClockSkewLease — Clock-Skew-Tolerant Bounded Leases & Drift-Aware Quorum
  Heartbeat Windows under Asynchronous Relays (H-28, AC-10).

  Formalizes asynchronous federated relays with bounded clock skew `deltaMax`
  (capped by policy `maxSkew`), drift-adjusted watermark lease and quorum
  heartbeat freshness windows, and Hybrid Logical Clock (HLC) monotonic
  anti-replay counters (physical tick + logical tie-breaker).

  Closes the clock-skew operational gap left open by H-26 (T9.1–T9.3), where
  zero-skew logical tick checks (`issuedAt ≤ nowTick ≤ issuedAt + ttl`) falsely
  reject honest relays under bounded physical clock drift, while unguarded skew
  tolerance breaks eclipse noninterference by extending stale-watermark replay
  beyond `ttl + 2 * maxSkew`.

  Theorems:
    T10.1 — Zero-skew false-rejection counterexample, unguarded-skew eclipse
      leak counterexample, drift-adjusted lease envelope characterization, and
      HLC order/advance monotonicity.
    T10.2 — Drift-Aware Lease & HLC Soundness / Noninterference: zero acceptance
      of over-skewed, expired, future-drifted, HLC-replayed, seq-replayed, or
      forged digests, and strict refinement of H-26 at zero skew.
    T10.3 — Bounded-Skew Clean Liveness (zero false rejections for honest relays
      within `|clock_verifier - clock_issuer| ≤ deltaMax` with monotonic HLC),
      digest merge equivalence, partition locality, and multi-relay chain
      noninterference.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.GossipEclipse

namespace AC.ClockSkewLease

open AC
open AC.FederatedEpoch
open AC.GossipEclipse

/-- Hybrid Logical Clock (HLC) timestamp pairing a physical clock tick with a
    monotonic logical tie-breaker counter. -/
structure HlcTimestamp where
  physical : Tick
  logical  : Nat
deriving DecidableEq, Repr

/-- Strict lexicographic order on HLC timestamps. -/
def hlcLt (a b : HlcTimestamp) : Bool :=
  decide (a.physical < b.physical ∨ (a.physical = b.physical ∧ a.logical < b.logical))

/-- Non-strict lexicographic order on HLC timestamps. -/
def hlcLe (a b : HlcTimestamp) : Bool :=
  decide (a.physical < b.physical ∨ (a.physical = b.physical ∧ a.logical ≤ b.logical))

/-- Pointwise lexicographic maximum of two HLC timestamps. -/
def hlcMax (a b : HlcTimestamp) : HlcTimestamp :=
  if hlcLe a b then b else a

/-- Standard HLC advance rule on receiving a remote HLC at local physical clock
    `nowTick`: strictly advances past both local and remote HLC timestamps. -/
def hlcAdvance (localHlc remoteHlc : HlcTimestamp) (nowTick : Tick) : HlcTimestamp :=
  let maxPhys := Nat.max nowTick (Nat.max localHlc.physical remoteHlc.physical)
  if maxPhys = localHlc.physical ∧ maxPhys = remoteHlc.physical then
    { physical := maxPhys, logical := Nat.max localHlc.logical remoteHlc.logical + 1 }
  else if maxPhys = localHlc.physical then
    { physical := maxPhys, logical := localHlc.logical + 1 }
  else if maxPhys = remoteHlc.physical then
    { physical := maxPhys, logical := remoteHlc.logical + 1 }
  else
    { physical := maxPhys, logical := 0 }

/-- Policy cap on tolerable clock skew: `deltaMax ≤ maxSkew`. -/
def skewBounded (deltaMax maxSkew : Tick) : Bool :=
  decide (deltaMax ≤ maxSkew)

/-- Drift-adjusted bounded lease freshness predicate:
    `issuedAt ≤ nowTick + deltaMax ∧ nowTick ≤ issuedAt + ttl + deltaMax`.
    Avoids `Nat` subtraction underflow while exactly capturing
    `issuedAt - deltaMax ≤ nowTick ≤ issuedAt + ttl + deltaMax`. -/
def skewLeaseFresh (issuedAt ttl nowTick deltaMax : Tick) : Bool :=
  decide (issuedAt ≤ nowTick + deltaMax ∧ nowTick ≤ issuedAt + ttl + deltaMax)

/-- Drift-adjusted watermark lease freshness check. -/
def skewWatermarkFresh (wm : LeasedWatermark) (nowTick deltaMax : Tick) : Bool :=
  skewLeaseFresh wm.issuedAt wm.leaseTtl nowTick deltaMax

/-- Drift-adjusted quorum heartbeat freshness check. -/
def skewHeartbeatFresh (hb : QuorumHeartbeat) (nowTick deltaMax : Tick) : Bool :=
  skewLeaseFresh hb.attestedAt hb.hbTtl nowTick deltaMax

/-- Bounded physical clock drift check for an HLC timestamp:
    `|ts.physical - nowTick| ≤ deltaMax`. -/
def hlcDriftBounded (ts : HlcTimestamp) (nowTick deltaMax : Tick) : Bool :=
  decide (ts.physical ≤ nowTick + deltaMax ∧ nowTick ≤ ts.physical + deltaMax)

/-- Per-relay monotonic anti-replay state tracking both sequence number floors
    and HLC timestamp floors for watermarks and quorum heartbeats. -/
structure SkewReplayState where
  minWatermarkSeq : SeqNum
  minHeartbeatSeq : SeqNum
  minWmHlc        : HlcTimestamp
  minHbHlc        : HlcTimestamp

/-- Advance the relay's skew-aware anti-replay state monotonically after
    observing a watermark and quorum heartbeat with HLC timestamps. -/
def advanceSkewReplayState (r : SkewReplayState)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat)
    (wmHlc hbHlc : HlcTimestamp) : SkewReplayState :=
  { minWatermarkSeq := Nat.max r.minWatermarkSeq wm.seq
  , minHeartbeatSeq := Nat.max r.minHeartbeatSeq hb.hbSeq
  , minWmHlc        := hlcMax r.minWmHlc wmHlc
  , minHbHlc        := hlcMax r.minHbHlc hbHlc }

/-- Project a `SkewReplayState` down to H-26's `ReplayState`. -/
def toReplayState (r : SkewReplayState) : ReplayState :=
  { minWatermarkSeq := r.minWatermarkSeq
  , minHeartbeatSeq := r.minHeartbeatSeq }

/-- Clock-skew-tolerant, HLC-hardened federated reference monitor (AC-10 / H-28).
    Requires:
      1. `deltaMax ≤ maxSkew` (policy-capped skew tolerance),
      2. valid watermark signature and valid quorum heartbeat attestation,
      3. drift-adjusted watermark lease and quorum heartbeat freshness,
      4. bounded HLC physical drift for both watermark and heartbeat,
      5. monotonic sequence numbers and monotonic HLC timestamps,
      6. non-stale provenance and clearance admissibility under effective view. -/
def allowClockSkewLease
    (nowTick deltaMax maxSkew : Tick)
    (localView : EpochVec)
    (wm : LeasedWatermark)
    (hb : QuorumHeartbeat)
    (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState)
    (clr : ClearancePolicy)
    (d : Digest) : Bool :=
  skewBounded deltaMax maxSkew &&
  wm.sigValid &&
  hb.quorumValid &&
  skewWatermarkFresh wm nowTick deltaMax &&
  skewHeartbeatFresh hb nowTick deltaMax &&
  hlcDriftBounded wmHlc nowTick deltaMax &&
  hlcDriftBounded hbHlc nowTick deltaMax &&
  watermarkMonotonic wm replay.minWatermarkSeq &&
  heartbeatMonotonic hb replay.minHeartbeatSeq &&
  hlcLe replay.minWmHlc wmHlc &&
  hlcLe replay.minHbHlc hbHlc &&
  d.all (entryAllowed (effectiveEclipseView localView wm hb) clr)

/-! ### T10.1 — Counterexamples, Drift-Adjusted Lease Envelope & HLC Order Laws -/

/-- T10.1a Counterexample: Zero-skew H-26 (`allowGossipEclipse`) falsely rejects
    an honest relay digest when the issuer's physical clock is 5 ticks ahead of
    the verifier's clock within bounded skew `deltaMax = 5 ≤ maxSkew = 10`,
    whereas `allowClockSkewLease` accepts it. -/
theorem T10_1_zero_skew_false_rejection :
    let nowTick : Tick := 100
    let deltaMax : Tick := 5
    let maxSkew : Tick := 10
    let localView : EpochVec := fun _ => 1
    let wm : LeasedWatermark :=
      { epochs := fun _ => 1, seq := 10, issuedAt := 105, leaseTtl := 20, sigValid := true }
    let hb : QuorumHeartbeat :=
      { floor := fun _ => 1, hbSeq := 10, attestedAt := 104, hbTtl := 20, quorumValid := true }
    let wmHlc : HlcTimestamp := { physical := 105, logical := 1 }
    let hbHlc : HlcTimestamp := { physical := 104, logical := 1 }
    let replay : SkewReplayState :=
      { minWatermarkSeq := 10, minHeartbeatSeq := 10
      , minWmHlc := { physical := 100, logical := 0 }
      , minHbHlc := { physical := 100, logical := 0 } }
    let clr : ClearancePolicy := fun _ _ => Level.confidential
    let d : Digest := [{ principal := 0, label := Level.confidential, sourceEpoch := 1 }]
    allowGossipEclipse nowTick localView wm hb (toReplayState replay) clr d = false ∧
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = true := by
  decide

/-- T10.1b Counterexample: Unguarded/excessive skew (`deltaMax = 100 > maxSkew = 5`)
    would allow a stale watermark aged well beyond `ttl + 2 * maxSkew` to pass
    `skewWatermarkFresh`, re-opening stale-watermark replay, whereas policy-capped
    `allowClockSkewLease` rejects it. -/
theorem T10_1_unguarded_skew_eclipse_leak :
    let nowTick : Tick := 200
    let badDelta : Tick := 100
    let maxSkew : Tick := 5
    let localView : EpochVec := fun _ => 1
    let staleWm : LeasedWatermark :=
      { epochs := fun _ => 1, seq := 10, issuedAt := 90, leaseTtl := 20, sigValid := true }
    let hb : QuorumHeartbeat :=
      { floor := fun _ => 1, hbSeq := 10, attestedAt := 198, hbTtl := 20, quorumValid := true }
    let wmHlc : HlcTimestamp := { physical := 195, logical := 1 }
    let hbHlc : HlcTimestamp := { physical := 198, logical := 1 }
    let replay : SkewReplayState :=
      { minWatermarkSeq := 10, minHeartbeatSeq := 10
      , minWmHlc := { physical := 190, logical := 0 }
      , minHbHlc := { physical := 190, logical := 0 } }
    let clr : ClearancePolicy := fun _ _ => Level.confidential
    let d : Digest := [{ principal := 0, label := Level.confidential, sourceEpoch := 1 }]
    skewWatermarkFresh staleWm nowTick badDelta = true ∧
    staleWm.issuedAt + staleWm.leaseTtl + 2 * maxSkew < nowTick ∧
    allowClockSkewLease nowTick badDelta maxSkew localView staleWm hb wmHlc hbHlc replay clr d = false := by
  decide

/-- T10.1c Exact characterization of drift-adjusted lease freshness. -/
theorem T10_1_skewLeaseFresh_iff (issuedAt ttl nowTick deltaMax : Tick) :
    skewLeaseFresh issuedAt ttl nowTick deltaMax = true ↔
      issuedAt ≤ nowTick + deltaMax ∧ nowTick ≤ issuedAt + ttl + deltaMax := by
  simp [skewLeaseFresh]

/-- T10.1d At zero skew (`deltaMax = 0`), `skewLeaseFresh` coincides exactly
    with H-26's `leaseFresh`. -/
theorem T10_1_skewLeaseFresh_zero_eq_leaseFresh (issuedAt ttl nowTick : Tick) :
    skewLeaseFresh issuedAt ttl nowTick 0 = leaseFresh issuedAt ttl nowTick := by
  simp [skewLeaseFresh, leaseFresh]

/-- T10.1e Expired drift-adjusted lease fails closed. -/
theorem T10_1_skewLeaseFresh_expired_false (issuedAt ttl nowTick deltaMax : Tick)
    (hexp : issuedAt + ttl + deltaMax < nowTick) :
    skewLeaseFresh issuedAt ttl nowTick deltaMax = false := by
  simp only [skewLeaseFresh, decide_eq_false_iff_not]
  intro h
  exact Nat.not_le_of_gt hexp h.2

/-- T10.1f Future-dated lease beyond `deltaMax` fails closed. -/
theorem T10_1_skewLeaseFresh_future_false (issuedAt ttl nowTick deltaMax : Tick)
    (hfut : nowTick + deltaMax < issuedAt) :
    skewLeaseFresh issuedAt ttl nowTick deltaMax = false := by
  simp only [skewLeaseFresh, decide_eq_false_iff_not]
  intro h
  exact Nat.not_le_of_gt hfut h.1

/-- T10.1g Effective acceptance window bound: under policy cap `deltaMax ≤ maxSkew`,
    any two clocks within `deltaMax` of the issuer satisfy a maximum total
    acceptance span of `ttl + 2 * maxSkew`. -/
theorem T10_1_effective_window_bound (issuedAt ttl nowTick1 nowTick2 deltaMax maxSkew : Tick)
    (hcap : deltaMax ≤ maxSkew)
    (h1 : skewLeaseFresh issuedAt ttl nowTick1 deltaMax = true)
    (h2 : skewLeaseFresh issuedAt ttl nowTick2 deltaMax = true) :
    nowTick2 ≤ nowTick1 + ttl + 2 * maxSkew := by
  rw [T10_1_skewLeaseFresh_iff] at h1 h2
  dsimp only [Tick] at *
  omega

/-- T10.1h HLC non-strict order is reflexive and transitive. -/
theorem T10_1_hlcLe_refl (a : HlcTimestamp) : hlcLe a a = true := by
  simp [hlcLe]

theorem T10_1_hlcLe_trans (a b c : HlcTimestamp)
    (hab : hlcLe a b = true) (hbc : hlcLe b c = true) :
    hlcLe a c = true := by
  simp only [hlcLe, decide_eq_true_eq] at hab hbc ⊢
  rcases a with ⟨pa, la⟩
  rcases b with ⟨pb, lb⟩
  rcases c with ⟨pc, lc⟩
  dsimp only [Tick] at *
  omega

/-- T10.1i `hlcLt a b = true` implies `hlcLe b a = false`. -/
theorem T10_1_hlcLt_implies_not_le (a b : HlcTimestamp)
    (hlt : hlcLt a b = true) : hlcLe b a = false := by
  simp only [hlcLt, decide_eq_true_eq] at hlt
  simp only [hlcLe, decide_eq_false_iff_not]
  rcases a with ⟨pa, la⟩
  rcases b with ⟨pb, lb⟩
  dsimp only [Tick] at *
  omega

/-- T10.1j `hlcMax` dominates both operands under `hlcLe`. -/
theorem T10_1_hlcMax_dominates (a b : HlcTimestamp) :
    hlcLe a (hlcMax a b) = true ∧ hlcLe b (hlcMax a b) = true := by
  unfold hlcMax
  cases h : hlcLe a b
  · simp only [Bool.false_eq_true, ↓reduceIte, T10_1_hlcLe_refl, true_and]
    simp only [hlcLe, decide_eq_false_iff_not] at h
    simp only [hlcLe, decide_eq_true_eq]
    rcases a with ⟨pa, la⟩
    rcases b with ⟨pb, lb⟩
    dsimp only [Tick] at *
    omega
  · exact ⟨h, T10_1_hlcLe_refl b⟩

/-- T10.1k `hlcAdvance` strictly increases past both local and remote HLCs. -/
theorem T10_1_hlcAdvance_strict (localHlc remoteHlc : HlcTimestamp) (nowTick : Tick) :
    hlcLt localHlc (hlcAdvance localHlc remoteHlc nowTick) = true ∧
    hlcLt remoteHlc (hlcAdvance localHlc remoteHlc nowTick) = true := by
  rcases localHlc with ⟨pl, ll⟩
  rcases remoteHlc with ⟨pr, lr⟩
  unfold hlcAdvance
  dsimp only
  have hm1 : pl ≤ Nat.max nowTick (Nat.max pl pr) :=
    Nat.le_trans (Nat.le_max_left pl pr) (Nat.le_max_right nowTick (Nat.max pl pr))
  have hm2 : pr ≤ Nat.max nowTick (Nat.max pl pr) :=
    Nat.le_trans (Nat.le_max_right pl pr) (Nat.le_max_right nowTick (Nat.max pl pr))
  have hll : ll ≤ Nat.max ll lr := Nat.le_max_left ll lr
  have hlr : lr ≤ Nat.max ll lr := Nat.le_max_right ll lr
  split
  · rename_i h1
    simp only [hlcLt, decide_eq_true_eq]
    constructor
    · right; exact ⟨h1.1.symm, Nat.lt_succ_of_le hll⟩
    · right; exact ⟨h1.2.symm, Nat.lt_succ_of_le hlr⟩
  · rename_i h1
    split
    · rename_i h2
      simp only [hlcLt, decide_eq_true_eq]
      have hne : Nat.max nowTick (Nat.max pl pr) ≠ pr := fun hr => h1 ⟨h2, hr⟩
      dsimp only [Tick] at *
      constructor
      · right; exact ⟨h2.symm, Nat.lt_succ_self ll⟩
      · left; omega
    · rename_i h2
      split
      · rename_i h3
        simp only [hlcLt, decide_eq_true_eq]
        dsimp only [Tick] at *
        constructor
        · left; omega
        · right; exact ⟨h3.symm, Nat.lt_succ_self lr⟩
      · rename_i h3
        simp only [hlcLt, decide_eq_true_eq]
        dsimp only [Tick] at *
        constructor
        · left; omega
        · left; omega

/-- T10.1l `advanceSkewReplayState` is monotonically non-decreasing in all
    sequence and HLC floors and absorbs the observed watermark and heartbeat. -/
theorem T10_1_advanceSkewReplayState_monotone (r : SkewReplayState)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp) :
    r.minWatermarkSeq ≤ (advanceSkewReplayState r wm hb wmHlc hbHlc).minWatermarkSeq ∧
    r.minHeartbeatSeq ≤ (advanceSkewReplayState r wm hb wmHlc hbHlc).minHeartbeatSeq ∧
    hlcLe r.minWmHlc (advanceSkewReplayState r wm hb wmHlc hbHlc).minWmHlc = true ∧
    hlcLe r.minHbHlc (advanceSkewReplayState r wm hb wmHlc hbHlc).minHbHlc = true ∧
    hlcLe wmHlc (advanceSkewReplayState r wm hb wmHlc hbHlc).minWmHlc = true ∧
    hlcLe hbHlc (advanceSkewReplayState r wm hb wmHlc hbHlc).minHbHlc = true := by
  refine ⟨Nat.le_max_left _ _, Nat.le_max_left _ _,
    (T10_1_hlcMax_dominates r.minWmHlc wmHlc).1,
    (T10_1_hlcMax_dominates r.minHbHlc hbHlc).1,
    (T10_1_hlcMax_dominates r.minWmHlc wmHlc).2,
    (T10_1_hlcMax_dominates r.minHbHlc hbHlc).2⟩

/-! ### T10.2 — Drift-Aware Lease & HLC Soundness / Noninterference -/

/-- T10.2a Excessive configured skew (`maxSkew < deltaMax`) fails closed. -/
theorem T10_2_excessive_skew_fail_closed
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hover : maxSkew < deltaMax) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = false := by
  have hsb : skewBounded deltaMax maxSkew = false := by
    simp only [skewBounded, decide_eq_false_iff_not]
    exact Nat.not_le_of_gt hover
  simp [allowClockSkewLease, hsb]

/-- T10.2b Expired drift-adjusted watermark lease fails closed. -/
theorem T10_2_expired_watermark_skew_fail_closed
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hexp : wm.issuedAt + wm.leaseTtl + deltaMax < nowTick) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = false := by
  have hf : skewWatermarkFresh wm nowTick deltaMax = false :=
    T10_1_skewLeaseFresh_expired_false wm.issuedAt wm.leaseTtl nowTick deltaMax hexp
  simp [allowClockSkewLease, hf]

/-- T10.2c Future-dated watermark beyond `deltaMax` fails closed. -/
theorem T10_2_future_watermark_skew_fail_closed
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hfut : nowTick + deltaMax < wm.issuedAt) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = false := by
  have hf : skewWatermarkFresh wm nowTick deltaMax = false :=
    T10_1_skewLeaseFresh_future_false wm.issuedAt wm.leaseTtl nowTick deltaMax hfut
  simp [allowClockSkewLease, hf]

/-- T10.2d Expired drift-adjusted quorum heartbeat fails closed. -/
theorem T10_2_expired_heartbeat_skew_fail_closed
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hexp : hb.attestedAt + hb.hbTtl + deltaMax < nowTick) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = false := by
  have hf : skewHeartbeatFresh hb nowTick deltaMax = false :=
    T10_1_skewLeaseFresh_expired_false hb.attestedAt hb.hbTtl nowTick deltaMax hexp
  simp [allowClockSkewLease, hf]

/-- T10.2e Out-of-bounds HLC physical clock drift fails closed. -/
theorem T10_2_hlc_drift_exceeded_fail_closed
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hdrift : nowTick + deltaMax < wmHlc.physical ∨ wmHlc.physical + deltaMax < nowTick ∨
              nowTick + deltaMax < hbHlc.physical ∨ hbHlc.physical + deltaMax < nowTick) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = false := by
  rcases hdrift with h | h | h | h
  · have hf : hlcDriftBounded wmHlc nowTick deltaMax = false := by
      simp only [hlcDriftBounded, decide_eq_false_iff_not]
      intro hc; exact Nat.not_le_of_gt h hc.1
    simp [allowClockSkewLease, hf]
  · have hf : hlcDriftBounded wmHlc nowTick deltaMax = false := by
      simp only [hlcDriftBounded, decide_eq_false_iff_not]
      intro hc; exact Nat.not_le_of_gt h hc.2
    simp [allowClockSkewLease, hf]
  · have hf : hlcDriftBounded hbHlc nowTick deltaMax = false := by
      simp only [hlcDriftBounded, decide_eq_false_iff_not]
      intro hc; exact Nat.not_le_of_gt h hc.1
    simp [allowClockSkewLease, hf]
  · have hf : hlcDriftBounded hbHlc nowTick deltaMax = false := by
      simp only [hlcDriftBounded, decide_eq_false_iff_not]
      intro hc; exact Nat.not_le_of_gt h hc.2
    simp [allowClockSkewLease, hf]

/-- T10.2f HLC anti-replay rollback (strictly older HLC, including same physical
    tick with smaller logical counter) fails closed. -/
theorem T10_2_hlc_replay_rollback_fail_closed
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hroll : hlcLt wmHlc replay.minWmHlc = true ∨ hlcLt hbHlc replay.minHbHlc = true) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = false := by
  rcases hroll with hw | hh
  · have hnot : hlcLe replay.minWmHlc wmHlc = false :=
      T10_1_hlcLt_implies_not_le wmHlc replay.minWmHlc hw
    simp [allowClockSkewLease, hnot]
  · have hnot : hlcLe replay.minHbHlc hbHlc = false :=
      T10_1_hlcLt_implies_not_le hbHlc replay.minHbHlc hh
    simp [allowClockSkewLease, hnot]

/-- T10.2g Forged watermark signature or invalid quorum attestation fails closed. -/
theorem T10_2_forged_sig_or_quorum_fail_closed
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hbad : wm.sigValid = false ∨ hb.quorumValid = false) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = false := by
  rcases hbad with hw | hh
  · simp [allowClockSkewLease, hw]
  · simp [allowClockSkewLease, hh]

/-- T10.2h Main Soundness & Noninterference Theorem: any digest accepted by
    `allowClockSkewLease` satisfies policy-capped skew, valid signatures/quorum,
    drift-adjusted lease/heartbeat freshness, bounded HLC drift, monotonic
    sequence & HLC floors, and non-stale provenance across local, watermark, and
    quorum views. -/
theorem T10_2_clock_skew_noninterference
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hallow : allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = true) :
    deltaMax ≤ maxSkew ∧
    wm.sigValid = true ∧
    hb.quorumValid = true ∧
    (wm.issuedAt ≤ nowTick + deltaMax ∧ nowTick ≤ wm.issuedAt + wm.leaseTtl + deltaMax) ∧
    (hb.attestedAt ≤ nowTick + deltaMax ∧ nowTick ≤ hb.attestedAt + hb.hbTtl + deltaMax) ∧
    (wmHlc.physical ≤ nowTick + deltaMax ∧ nowTick ≤ wmHlc.physical + deltaMax) ∧
    (hbHlc.physical ≤ nowTick + deltaMax ∧ nowTick ≤ hbHlc.physical + deltaMax) ∧
    replay.minWatermarkSeq ≤ wm.seq ∧
    replay.minHeartbeatSeq ≤ hb.hbSeq ∧
    hlcLe replay.minWmHlc wmHlc = true ∧
    hlcLe replay.minHbHlc hbHlc = true ∧
    (∀ e ∈ d,
      localView e.principal ≤ e.sourceEpoch ∧
      wm.epochs e.principal ≤ e.sourceEpoch ∧
      hb.floor e.principal ≤ e.sourceEpoch) := by
  simp only [allowClockSkewLease, Bool.and_eq_true, List.all_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsb, hsig⟩, hq⟩, hwf⟩, hhf⟩, hwd⟩, hhd⟩, hwm⟩, hhm⟩, hwhlc⟩, hhhlc⟩, hall⟩
  refine ⟨?_, hsig, hq, ?_, ?_, ?_, ?_, ?_, ?_, hwhlc, hhhlc, ?_⟩
  · simpa [skewBounded] using hsb
  · simpa [skewWatermarkFresh, skewLeaseFresh] using hwf
  · simpa [skewHeartbeatFresh, skewLeaseFresh] using hhf
  · simpa [hlcDriftBounded] using hwd
  · simpa [hlcDriftBounded] using hhd
  · simpa [watermarkMonotonic] using hwm
  · simpa [heartbeatMonotonic] using hhm
  · intro e he
    have heAll := hall e he
    simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq] at heAll
    have hdom := T9_1_effectiveEclipseView_dominates localView wm hb
    exact ⟨Nat.le_trans (hdom.1 e.principal) heAll.1,
           Nat.le_trans (hdom.2.1 e.principal) heAll.1,
           Nat.le_trans (hdom.2.2 e.principal) heAll.1⟩

/-- T10.2i Strict Refinement of H-26 at Zero Skew: when `deltaMax = 0`,
    acceptance by `allowClockSkewLease` implies acceptance by H-26's
    `allowGossipEclipse`. -/
theorem T10_2_zero_skew_refines_gossip_eclipse
    (nowTick maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hallow : allowClockSkewLease nowTick 0 maxSkew localView wm hb wmHlc hbHlc replay clr d = true) :
    allowGossipEclipse nowTick localView wm hb (toReplayState replay) clr d = true := by
  simp only [allowClockSkewLease, Bool.and_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsig⟩, hq⟩, hwf⟩, hhf⟩, _⟩, _⟩, hwm⟩, hhm⟩, _⟩, _⟩, hall⟩
  simp only [allowGossipEclipse, Bool.and_eq_true]
  have hwf0 : watermarkFresh wm nowTick = true := by
    simpa [watermarkFresh, skewWatermarkFresh, T10_1_skewLeaseFresh_zero_eq_leaseFresh] using hwf
  have hhf0 : heartbeatFresh hb nowTick = true := by
    simpa [heartbeatFresh, skewHeartbeatFresh, T10_1_skewLeaseFresh_zero_eq_leaseFresh] using hhf
  exact ⟨⟨⟨⟨⟨⟨hsig, hq⟩, hwf0⟩, hhf0⟩, hwm⟩, hhm⟩, hall⟩

/-! ### T10.3 — Bounded-Skew Clean Liveness, Digest Merge, Locality & Chain Composition -/

/-- T10.3a Bounded-Skew Clean Liveness: for honest relays with `deltaMax ≤ maxSkew`
    and bounded physical clock skew `|clock_verifier - clock_issuer| ≤ deltaMax`,
    any valid non-revoked digest with monotonic sequences and monotonic HLCs is
    accepted with zero false rejections. -/
theorem T10_3_bounded_skew_clean_liveness
    (nowTick issuerTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (hcap : deltaMax ≤ maxSkew)
    (hskew : issuerTick ≤ nowTick + deltaMax ∧ nowTick ≤ issuerTick + deltaMax)
    (hsig : wm.sigValid = true)
    (hq : hb.quorumValid = true)
    (hwmIss : wm.issuedAt ≤ issuerTick ∧ issuerTick ≤ wm.issuedAt + wm.leaseTtl)
    (hhbIss : hb.attestedAt ≤ issuerTick ∧ issuerTick ≤ hb.attestedAt + hb.hbTtl)
    (hwmHlcPhys : wmHlc.physical = issuerTick)
    (hhbHlcPhys : hbHlc.physical = issuerTick)
    (hwmSeq : replay.minWatermarkSeq ≤ wm.seq)
    (hhbSeq : replay.minHeartbeatSeq ≤ hb.hbSeq)
    (hwmHlcMono : hlcLe replay.minWmHlc wmHlc = true)
    (hhbHlcMono : hlcLe replay.minHbHlc hbHlc = true)
    (hfresh : ∀ e ∈ d, effectiveEclipseView localView wm hb e.principal ≤ e.sourceEpoch)
    (hclr : ∀ e ∈ d, Level.allow e.label (clr e.principal (effectiveEclipseView localView wm hb e.principal)) = true) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d = true := by
  simp only [allowClockSkewLease, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hsig⟩, hq⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hwmHlcMono⟩, hhbHlcMono⟩, ?_⟩
  · simp [skewBounded, hcap]
  · simp only [skewWatermarkFresh, skewLeaseFresh, decide_eq_true_eq]
    dsimp only [Tick] at *; omega
  · simp only [skewHeartbeatFresh, skewLeaseFresh, decide_eq_true_eq]
    dsimp only [Tick] at *; omega
  · simp only [hlcDriftBounded, hwmHlcPhys, decide_eq_true_eq]
    dsimp only [Tick] at *; omega
  · simp only [hlcDriftBounded, hhbHlcPhys, decide_eq_true_eq]
    dsimp only [Tick] at *; omega
  · simp [watermarkMonotonic, hwmSeq]
  · simp [heartbeatMonotonic, hhbSeq]
  · intro e he
    simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hfresh e he, hclr e he⟩

/-- T10.3b Digest Merge Equivalence: merging two digests `d1 ++ d2` is accepted
    by `allowClockSkewLease` iff both `d1` and `d2` are individually accepted. -/
theorem T10_3_digest_merge_iff
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr (d1 ++ d2) = true ↔
      (allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d1 = true ∧
       allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d2 = true) := by
  simp only [allowClockSkewLease, Bool.and_eq_true, List.all_append]
  constructor
  · intro ⟨hpre, h1, h2⟩
    exact ⟨⟨hpre, h1⟩, ⟨hpre, h2⟩⟩
  · intro ⟨⟨hpre, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hpre, h1, h2⟩

/-- T10.3c Partition Locality: epoch churn on an unrelated principal `q` not
    present in `d` does not affect `allowClockSkewLease`. -/
theorem T10_3_partition_locality
    (nowTick deltaMax maxSkew : Tick) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (wmHlc hbHlc : HlcTimestamp)
    (replay : SkewReplayState) (clr : ClearancePolicy) (d : Digest)
    (q : Principal) (newLocal newWm newFloor : Epoch)
    (hunrel : ∀ e ∈ d, e.principal ≠ q) :
    allowClockSkewLease nowTick deltaMax maxSkew
      (bumpVec localView q newLocal)
      { wm with epochs := bumpVec wm.epochs q newWm }
      { hb with floor := bumpVec hb.floor q newFloor }
      wmHlc hbHlc replay clr d =
    allowClockSkewLease nowTick deltaMax maxSkew localView wm hb wmHlc hbHlc replay clr d := by
  unfold allowClockSkewLease
  have hwf : skewWatermarkFresh { wm with epochs := bumpVec wm.epochs q newWm } nowTick deltaMax =
             skewWatermarkFresh wm nowTick deltaMax := rfl
  have hhf : skewHeartbeatFresh { hb with floor := bumpVec hb.floor q newFloor } nowTick deltaMax =
             skewHeartbeatFresh hb nowTick deltaMax := rfl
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

/-- A single hop in an asynchronous clock-skew-tolerant federated relay chain. -/
structure SkewRelayHop where
  nowTick   : Tick
  deltaMax  : Tick
  maxSkew   : Tick
  localView : EpochVec
  wm        : LeasedWatermark
  hb        : QuorumHeartbeat
  wmHlc     : HlcTimestamp
  hbHlc     : HlcTimestamp
  clr       : ClearancePolicy

/-- Inductive predicate: every hop in a skew-tolerant relay chain accepts `d`
    while propagating the running watermark view and advancing the skew-aware
    anti-replay state (sequences + HLCs). -/
def allowClockSkewChain (runningWm : EpochVec) (replay : SkewReplayState)
    (hops : List SkewRelayHop) (d : Digest) : Bool :=
  match hops with
  | [] => true
  | h :: rest =>
      let mergedWm : LeasedWatermark := { h.wm with epochs := joinVec runningWm h.wm.epochs }
      let nextWm : EpochVec := effectiveEclipseView h.localView mergedWm h.hb
      let nextReplay : SkewReplayState := advanceSkewReplayState replay mergedWm h.hb h.wmHlc h.hbHlc
      allowClockSkewLease h.nowTick h.deltaMax h.maxSkew h.localView mergedWm h.hb h.wmHlc h.hbHlc replay h.clr d &&
      allowClockSkewChain nextWm nextReplay rest d

/-- T10.3d Multi-Relay Clock-Skew & HLC Chain Noninterference: if a chain of
    asynchronous relays accepts `d`, then every hop obeys policy-capped skew,
    drift-adjusted freshness, monotonic sequences & HLC floors above the initial
    replay state, and non-stale provenance against both its own view and the
    accumulated running watermark. -/
theorem T10_3_skew_chain_noninterference (runningWm : EpochVec) (replay : SkewReplayState)
    (hops : List SkewRelayHop) (d : Digest)
    (hchain : allowClockSkewChain runningWm replay hops d = true) :
    ∀ h ∈ hops,
      h.deltaMax ≤ h.maxSkew ∧
      h.wm.sigValid = true ∧
      h.hb.quorumValid = true ∧
      (h.wm.issuedAt ≤ h.nowTick + h.deltaMax ∧ h.nowTick ≤ h.wm.issuedAt + h.wm.leaseTtl + h.deltaMax) ∧
      (h.hb.attestedAt ≤ h.nowTick + h.deltaMax ∧ h.nowTick ≤ h.hb.attestedAt + h.hb.hbTtl + h.deltaMax) ∧
      replay.minWatermarkSeq ≤ h.wm.seq ∧
      replay.minHeartbeatSeq ≤ h.hb.hbSeq ∧
      hlcLe replay.minWmHlc h.wmHlc = true ∧
      hlcLe replay.minHbHlc h.hbHlc = true ∧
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
      simp only [allowClockSkewChain, Bool.and_eq_true] at hchain
      rcases hchain with ⟨hhead, htail⟩
      let mergedWm : LeasedWatermark := { hd.wm with epochs := joinVec runningWm hd.wm.epochs }
      have hspec := T10_2_clock_skew_noninterference hd.nowTick hd.deltaMax hd.maxSkew
        hd.localView mergedWm hd.hb hd.wmHlc hd.hbHlc replay hd.clr d hhead
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hmem
      · rcases hspec with ⟨hcap, hsig, hq, hwf, hhf, _, _, hwm, hhm, hwhlc, hhhlc, hprov⟩
        refine ⟨hcap, hsig, hq, hwf, hhf, hwm, hhm, hwhlc, hhhlc, ?_⟩
        intro e he
        rcases hprov e he with ⟨hloc, hmwm, hhb⟩
        exact ⟨hloc, Nat.le_trans (Nat.le_max_right _ _) hmwm, hhb,
               Nat.le_trans (Nat.le_max_left _ _) hmwm⟩
      · have htl := ih (effectiveEclipseView hd.localView mergedWm hd.hb)
          (advanceSkewReplayState replay mergedWm hd.hb hd.wmHlc hd.hbHlc) htail h hmem
        have hrm := T10_1_advanceSkewReplayState_monotone replay mergedWm hd.hb hd.wmHlc hd.hbHlc
        rcases htl with ⟨hcap, hsig, hq, hwf, hhf, hwm, hhm, hwhlc, hhhlc, hprov⟩
        refine ⟨hcap, hsig, hq, hwf, hhf,
                Nat.le_trans hrm.1 hwm,
                Nat.le_trans hrm.2.1 hhm,
                T10_1_hlcLe_trans _ _ _ hrm.2.2.1 hwhlc,
                T10_1_hlcLe_trans _ _ _ hrm.2.2.2.1 hhhlc, ?_⟩
        intro e he
        rcases hprov e he with ⟨hloc, hwm', hhb', hrun'⟩
        have hdom := (T9_1_effectiveEclipseView_dominates hd.localView mergedWm hd.hb).2.1 e.principal
        have hrun : runningWm e.principal ≤ effectiveEclipseView hd.localView mergedWm hd.hb e.principal :=
          Nat.le_trans (Nat.le_max_left _ _) hdom
        exact ⟨hloc, hwm', hhb', Nat.le_trans hrun hrun'⟩

end AC.ClockSkewLease
