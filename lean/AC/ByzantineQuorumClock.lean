/-
  AC.ByzantineQuorumClock — Median-Timestamp Quorum Aggregation & Byzantine
  Signer Skew-Dispersion Resistance (H-32, AC-11).

  Formalizes a quorum of n signer timestamps of which at most f are Byzantine
  (n ≥ 3f + 1), sorted by insertion sort, the trimmed median s[(n-1)/2] (which
  lies inside the trimmed core s[f] .. s[n-1-f]), the trimmed-core dispersion
  cap s[n-1-f] - s[f] ≤ 2 * maxSkew, and a drift-adjusted lease envelope
  anchored at the aggregated median timestamp, combined with epoch-vector
  watermark and monotonic sequence freshness.

  Theorems:
    T11.1 — Honest-Hull Bracketing / Byzantine Skew-Inflation Immunity.
    T11.2 — Dispersion-Capped Lease Soundness & Noninterference.
    T11.3 — Honest-Quorum Completeness.

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/

import AC.ClockSkewLease

namespace AC.ByzantineQuorumClock

open AC
open AC.FederatedEpoch
open AC.GossipEclipse
open AC.ClockSkewLease

abbrev SignerId := Nat

structure SignerSample where
  signer : SignerId
  ts     : Tick
deriving DecidableEq, Repr

def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAsc x ys

def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insertAsc x (insertionSort xs)

theorem insertAsc_perm (x : Nat) (l : List Nat) : (insertAsc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertAsc]
  | cons y ys ih =>
    unfold insertAsc
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem insertionSort_perm (l : List Nat) : (insertionSort l).Perm l := by
  induction l with
  | nil => simp [insertionSort]
  | cons x xs ih => exact (insertAsc_perm x _).trans (ih.cons x)

@[simp] theorem length_insertionSort (l : List Nat) : (insertionSort l).length = l.length :=
  (insertionSort_perm l).length_eq

theorem insertAsc_sorted (x : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) :
    (insertAsc x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertAsc]
  | cons y ys ih =>
    unfold insertAsc
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact Nat.le_trans hxy ((List.pairwise_cons.mp h).1 z hzy)
    · rename_i hxy
      have hyx : y ≤ x := Nat.le_of_not_ge hxy
      have hp := List.pairwise_cons.mp h
      refine List.pairwise_cons.mpr ⟨?_, ih hp.2⟩
      intro z hz
      have hz' : z ∈ x :: ys := (insertAsc_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with rfl | hzy
      · exact hyx
      · exact hp.1 z hzy

theorem insertionSort_sorted (l : List Nat) : (insertionSort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertionSort]
  | cons x xs ih => exact insertAsc_sorted x _ ih

def sortedTimestamps (samples : List SignerSample) : List Nat :=
  insertionSort (samples.map (·.ts))

@[simp] theorem length_sortedTimestamps (samples : List SignerSample) :
    (sortedTimestamps samples).length = samples.length := by
  simp [sortedTimestamps]

theorem sortedTimestamps_perm (samples : List SignerSample) :
    (sortedTimestamps samples).Perm (samples.map (·.ts)) :=
  insertionSort_perm _

theorem sortedTimestamps_sorted (samples : List SignerSample) :
    (sortedTimestamps samples).Pairwise (· ≤ ·) :=
  insertionSort_sorted _

def sortedAt (samples : List SignerSample) (i : Nat) : Nat :=
  (sortedTimestamps samples).getD i 0

def trimmedMedian (samples : List SignerSample) : Nat :=
  sortedAt samples ((samples.length - 1) / 2)

def trimmedLow (samples : List SignerSample) (f : Nat) : Nat := sortedAt samples f

def trimmedHigh (samples : List SignerSample) (f : Nat) : Nat :=
  sortedAt samples (samples.length - 1 - f)

def trimmedDispersion (samples : List SignerSample) (f : Nat) : Nat :=
  trimmedHigh samples f - trimmedLow samples f

def dispersionCapped (samples : List SignerSample) (f maxSkew : Nat) : Bool :=
  decide (trimmedDispersion samples f ≤ 2 * maxSkew)

def naiveMaxAnchor (samples : List SignerSample) : Nat :=
  (samples.map (·.ts)).foldl Nat.max 0

def naiveMinAnchor (samples : List SignerSample) : Nat :=
  sortedAt samples 0

def naiveSingleAnchor (samples : List SignerSample) : Nat :=
  ((samples.map (·.ts)).head?).getD 0

def quorumBoundOk (samples : List SignerSample) (f : Nat) : Bool :=
  decide (3 * f + 1 ≤ samples.length)

def distinctSigners : List SignerSample → Bool
  | [] => true
  | s :: rest => !(rest.any (fun t => t.signer = s.signer)) && distinctSigners rest

def countInHull (samples : List SignerSample) (lo hi : Nat) : Nat :=
  samples.countP (fun s => decide (lo ≤ s.ts ∧ s.ts ≤ hi))

def honestHull (samples : List SignerSample) (f lo hi : Nat) : Prop :=
  samples.length - f ≤ countInHull samples lo hi

theorem countP_take_le (p : Nat → Bool) (l : List Nat) (k : Nat) :
    (l.take k).countP p ≤ l.countP p := by
  have h := List.take_append_drop k l
  conv => rhs; rw [← h]
  rw [List.countP_append]
  exact Nat.le_add_right _ _

theorem sorted_count_below (s : List Nat) (hs : s.Pairwise (· ≤ ·)) (k lo : Nat)
    (hk : k < s.length) (hlt : s[k] < lo) :
    k + 1 ≤ s.countP (fun x => decide (x < lo)) := by
  have hlen : (s.take (k + 1)).length = k + 1 := by
    rw [List.length_take]; omega
  have hall : ∀ x ∈ s.take (k + 1), (decide (x < lo)) = true := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hi
    have hik : i ≤ k := by omega
    have hi' : i < s.length := by omega
    rw [List.getElem_take]
    rw [decide_eq_true_eq]
    by_cases hik' : i = k
    · subst hik'; exact hlt
    · have := (List.pairwise_iff_getElem.mp hs) i k hi' hk (by omega)
      omega
  have hc : (s.take (k + 1)).countP (fun x => decide (x < lo)) = k + 1 := by
    rw [List.countP_eq_length_filter, List.filter_eq_self.mpr hall, hlen]
  have := countP_take_le (fun x => decide (x < lo)) s (k + 1)
  omega

theorem sorted_count_above (s : List Nat) (hs : s.Pairwise (· ≤ ·)) (j hi : Nat)
    (hj : j < s.length) (hgt : hi < s[j]) :
    s.length - j ≤ s.countP (fun x => decide (hi < x)) := by
  have hlen : (s.drop j).length = s.length - j := List.length_drop
  have hall : ∀ x ∈ s.drop j, (decide (hi < x)) = true := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hi'
    rw [List.getElem_drop, decide_eq_true_eq]
    by_cases hij : i = 0
    · subst hij; simpa using hgt
    · have := (List.pairwise_iff_getElem.mp hs) j (j + i) hj (by omega) (by omega)
      omega
  have hc : (s.drop j).countP (fun x => decide (hi < x)) = s.length - j := by
    rw [List.countP_eq_length_filter, List.filter_eq_self.mpr hall, hlen]
  have h := List.take_append_drop j s
  have hsum : s.countP (fun x => decide (hi < x)) =
      (s.take j).countP (fun x => decide (hi < x)) + (s.drop j).countP (fun x => decide (hi < x)) := by
    conv => lhs; rw [← h]
    rw [List.countP_append]
  omega

theorem countInHull_eq (samples : List SignerSample) (lo hi : Nat) :
    countInHull samples lo hi =
      (samples.map (·.ts)).countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) := by
  simp [countInHull, List.countP_map, Function.comp_def]

theorem count_partition (l : List Nat) (lo hi : Nat) (hlh : lo ≤ hi) :
    l.length = l.countP (fun x => decide (x < lo)) +
      l.countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) +
      l.countP (fun x => decide (hi < x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons, List.countP_cons]
    rcases Nat.lt_or_ge a lo with h1 | h1
    · have e1 : decide (a < lo) = true := decide_eq_true h1
      have e2 : decide (lo ≤ a ∧ a ≤ hi) = false := decide_eq_false (by omega)
      have e3 : decide (hi < a) = false := decide_eq_false (by omega)
      rw [e1, e2, e3]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
    · rcases Nat.lt_or_ge hi a with h3 | h3
      · have e1 : decide (a < lo) = false := decide_eq_false (by omega)
        have e2 : decide (lo ≤ a ∧ a ≤ hi) = false := decide_eq_false (by omega)
        have e3 : decide (hi < a) = true := decide_eq_true h3
        rw [e1, e2, e3]
        simp only [↓reduceIte, Bool.false_eq_true]
        omega
      · have e1 : decide (a < lo) = false := decide_eq_false (by omega)
        have e2 : decide (lo ≤ a ∧ a ≤ hi) = true := decide_eq_true ⟨h1, h3⟩
        have e3 : decide (hi < a) = false := decide_eq_false (by omega)
        rw [e1, e2, e3]
        simp only [↓reduceIte, Bool.false_eq_true]
        omega

theorem hull_lo_le_hi (samples : List SignerSample) (f lo hi : Nat)
    (hb : 3 * f + 1 ≤ samples.length) (hh : honestHull samples f lo hi) : lo ≤ hi := by
  unfold honestHull at hh
  by_cases hc : lo ≤ hi
  · exact hc
  · exfalso
    have hz : countInHull samples lo hi = 0 := by
      unfold countInHull
      rw [List.countP_eq_zero]
      intro s _
      simp only [decide_eq_true_eq]
      omega
    omega

theorem sorted_counts (samples : List SignerSample) (lo hi : Nat) :
    (sortedTimestamps samples).countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) = countInHull samples lo hi ∧
    (sortedTimestamps samples).length = samples.length := by
  refine ⟨?_, length_sortedTimestamps samples⟩
  rw [countInHull_eq]
  exact (sortedTimestamps_perm samples).countP_eq _

theorem trimmed_core_bracketed (samples : List SignerSample) (f lo hi : Nat)
    (hb : quorumBoundOk samples f = true)
    (hh : honestHull samples f lo hi) :
    lo ≤ trimmedLow samples f ∧ trimmedHigh samples f ≤ hi ∧
    trimmedLow samples f ≤ trimmedHigh samples f ∧
    ∀ k, f ≤ k → k ≤ samples.length - 1 - f →
      trimmedLow samples f ≤ sortedAt samples k ∧ sortedAt samples k ≤ trimmedHigh samples f := by
  have hb' : 3 * f + 1 ≤ samples.length := by simpa [quorumBoundOk] using hb
  have hlen : (sortedTimestamps samples).length = samples.length := length_sortedTimestamps samples
  have hsorted : (sortedTimestamps samples).Pairwise (· ≤ ·) := sortedTimestamps_sorted samples
  have hfl : f < (sortedTimestamps samples).length := by omega
  have hhl : samples.length - 1 - f < (sortedTimestamps samples).length := by omega
  have hget : ∀ i (h : i < (sortedTimestamps samples).length), sortedAt samples i = (sortedTimestamps samples)[i] := by
    intro i h; simp [sortedAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have hin : samples.length - f ≤ (sortedTimestamps samples).countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) := by
    rw [(sorted_counts samples lo hi).1]; exact hh
  have hlh : lo ≤ hi := hull_lo_le_hi samples f lo hi hb' hh
  have hpart := count_partition (sortedTimestamps samples) lo hi hlh
  have hlow : lo ≤ (sortedTimestamps samples)[f] := by
    by_cases hc : lo ≤ (sortedTimestamps samples)[f]
    · exact hc
    · have := sorted_count_below (sortedTimestamps samples) hsorted f lo hfl (by omega)
      omega
  have hhigh : (sortedTimestamps samples)[samples.length - 1 - f] ≤ hi := by
    by_cases hc : (sortedTimestamps samples)[samples.length - 1 - f] ≤ hi
    · exact hc
    · have := sorted_count_above (sortedTimestamps samples) hsorted (samples.length - 1 - f) hi hhl (by omega)
      omega
  have hmono : ∀ i j, i ≤ j → (hj : j < (sortedTimestamps samples).length) →
      (sortedTimestamps samples).getD i 0 ≤ (sortedTimestamps samples).getD j 0 := by
    intro i j hij hj
    by_cases he : i = j
    · subst he; exact Nat.le_refl _
    · have hi : i < (sortedTimestamps samples).length := by omega
      have := (List.pairwise_iff_getElem.mp hsorted) i j hi hj (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trimmedLow, hget f hfl]; exact hlow
  · rw [trimmedHigh, hget _ hhl]; exact hhigh
  · simp only [trimmedLow, trimmedHigh, sortedAt]
    exact hmono f _ (by omega) hhl
  · intro k hfk hk
    have hkl : k < (sortedTimestamps samples).length := by omega
    simp only [trimmedLow, trimmedHigh, sortedAt]
    exact ⟨hmono f k hfk hkl, hmono k _ hk hhl⟩

theorem median_index_in_core (n f : Nat) (hb : 3 * f + 1 ≤ n) :
    f ≤ (n - 1) / 2 ∧ (n - 1) / 2 ≤ n - 1 - f := by
  omega

/-! ### T11.1 — Honest-Hull Bracketing / Byzantine Skew-Inflation Immunity -/

/-- T11.1a Honest-Hull Bracketing: if at least `n - f` quorum timestamps lie in
    `[lo, hi]` and `n ≥ 3f + 1`, the trimmed median lies in `[lo, hi]`,
    regardless of the values of the (at most `f`) Byzantine timestamps. -/
theorem T11_1_honest_hull_bracketing (samples : List SignerSample) (f lo hi : Nat)
    (hb : quorumBoundOk samples f = true)
    (hh : honestHull samples f lo hi) :
    lo ≤ trimmedMedian samples ∧ trimmedMedian samples ≤ hi := by
  have hb' : 3 * f + 1 ≤ samples.length := by simpa [quorumBoundOk] using hb
  have hbr := trimmed_core_bracketed samples f lo hi hb hh
  have hidx := median_index_in_core samples.length f hb'
  have hm := hbr.2.2.2 ((samples.length - 1) / 2) hidx.1 hidx.2
  exact ⟨Nat.le_trans hbr.1 hm.1, Nat.le_trans hm.2 hbr.2.1⟩

/-- T11.1b The trimmed core is bracketed by the honest hull, so the trimmed-core
    dispersion is at most the honest hull width `hi - lo`. -/
theorem T11_1_trimmed_core_dispersion_le_hull (samples : List SignerSample) (f lo hi : Nat)
    (hb : quorumBoundOk samples f = true)
    (hh : honestHull samples f lo hi) :
    lo ≤ trimmedLow samples f ∧ trimmedHigh samples f ≤ hi ∧
    trimmedDispersion samples f ≤ hi - lo := by
  have hbr := trimmed_core_bracketed samples f lo hi hb hh
  refine ⟨hbr.1, hbr.2.1, ?_⟩
  unfold trimmedDispersion
  omega

/-- T11.1c The trimmed median lies within the trimmed core. -/
theorem T11_1_median_in_trimmed_core (samples : List SignerSample) (f : Nat)
    (hb : quorumBoundOk samples f = true) :
    trimmedLow samples f ≤ trimmedMedian samples ∧
    trimmedMedian samples ≤ trimmedHigh samples f := by
  have hb' : 3 * f + 1 ≤ samples.length := by simpa [quorumBoundOk] using hb
  have hlen : (sortedTimestamps samples).length = samples.length := length_sortedTimestamps samples
  have hsorted := sortedTimestamps_sorted samples
  have hidx := median_index_in_core samples.length f hb'
  have hmono : ∀ i j, i ≤ j → j < (sortedTimestamps samples).length →
      (sortedTimestamps samples).getD i 0 ≤ (sortedTimestamps samples).getD j 0 := by
    intro i j hij hj
    by_cases he : i = j
    · subst he; exact Nat.le_refl _
    · have hi : i < (sortedTimestamps samples).length := by omega
      have := (List.pairwise_iff_getElem.mp hsorted) i j hi hj (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this
  have hm : (samples.length - 1) / 2 < (sortedTimestamps samples).length := by omega
  have hh' : samples.length - 1 - f < (sortedTimestamps samples).length := by omega
  unfold trimmedLow trimmedHigh trimmedMedian sortedAt
  exact ⟨hmono _ _ hidx.1 hm, hmono _ _ hidx.2 hh'⟩

/-- T11.1d Under the honest-hull condition with `hi ≤ lo + 2 * maxSkew`, the
    trimmed-core dispersion cap holds automatically. -/
theorem T11_1_dispersion_cap_of_honest_hull (samples : List SignerSample) (f lo hi maxSkew : Nat)
    (hb : quorumBoundOk samples f = true)
    (hh : honestHull samples f lo hi)
    (hw : hi ≤ lo + 2 * maxSkew) :
    dispersionCapped samples f maxSkew = true := by
  have := (T11_1_trimmed_core_dispersion_le_hull samples f lo hi hb hh).2.2
  simp only [dispersionCapped, decide_eq_true_eq]
  omega

/-- Canonical honest quorum `[95, 96, 97]` (`t_true = 96`, `maxSkew = 5`)
    plus one Byzantine signer `b`. -/
def honestQuorumWith (b : Tick) : List SignerSample :=
  [{ signer := 0, ts := 95 }, { signer := 1, ts := 96 }, { signer := 2, ts := 97 },
   { signer := 3, ts := b }]

/-- T11.1e Byzantine skew-inflation immunity: for every Byzantine timestamp `b`,
    the trimmed median of `honestQuorumWith b` stays in the honest hull
    `[95, 97]` (`n = 4`, `f = 1`). -/
theorem T11_1_byzantine_inflation_immunity (b : Tick) :
    95 ≤ trimmedMedian (honestQuorumWith b) ∧ trimmedMedian (honestQuorumWith b) ≤ 97 := by
  exact T11_1_honest_hull_bracketing (honestQuorumWith b) 1 95 97 (by rfl) (by
    unfold honestHull countInHull honestQuorumWith
    simp only [List.countP_cons, List.countP_nil, List.length_cons, List.length_nil]
    by_cases hb : 95 ≤ b ∧ b ≤ 97 <;> simp [hb] <;> omega)

/-- T11.1f Counterexample: the naive maximum anchor is inflated arbitrarily by a
    single Byzantine `+large` timestamp, while the trimmed median is not. -/
theorem T11_1_naive_max_inflation_counterexample :
    naiveMaxAnchor (honestQuorumWith 100000) = 100000 ∧
    naiveSingleAnchor [{ signer := 3, ts := 100000 }, { signer := 0, ts := 95 }] = 100000 ∧
    trimmedMedian (honestQuorumWith 100000) = 96 := by
  decide

/-- T11.1g Counterexample: the naive minimum anchor is deflated arbitrarily by a
    single Byzantine `-large` timestamp (premature anchor), while the trimmed
    median is not. -/
theorem T11_1_naive_min_deflation_counterexample :
    naiveMinAnchor (honestQuorumWith 0) = 0 ∧
    trimmedMedian (honestQuorumWith 0) = 95 := by
  decide

/-- T11.1h Insertion sort agrees with ascending order on concrete quorums. -/
theorem T11_1_sorted_witness :
    sortedTimestamps (honestQuorumWith 100000) = [95, 96, 97, 100000] ∧
    sortedTimestamps (honestQuorumWith 0) = [0, 95, 96, 97] := by
  decide

/-! ### Reference monitor -/

/-- Byzantine-quorum-clock federated reference monitor (AC-11 / H-32). -/
def allowByzantineQuorumClock
    (nowTick deltaMax maxSkew f : Tick)
    (samples : List SignerSample)
    (localView : EpochVec)
    (wm : LeasedWatermark)
    (hb : QuorumHeartbeat)
    (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy)
    (d : Digest) : Bool :=
  wm.sigValid &&
  hb.quorumValid &&
  quorumBoundOk samples f &&
  distinctSigners samples &&
  skewBounded deltaMax maxSkew &&
  dispersionCapped samples f maxSkew &&
  skewLeaseFresh (trimmedMedian samples) wm.leaseTtl nowTick deltaMax &&
  skewLeaseFresh (trimmedMedian samples) hb.hbTtl nowTick deltaMax &&
  watermarkMonotonic wm minWmSeq &&
  heartbeatMonotonic hb minHbSeq &&
  d.all (entryAllowed (effectiveEclipseView localView wm hb) clr)

/-! ### T11.2 — Dispersion-Capped Lease Soundness & Noninterference -/

/-- T11.2a Quorum underflow (`n < 3f + 1`) fails closed. -/
theorem T11_2_quorum_underflow_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hu : samples.length < 3 * f + 1) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  have h : quorumBoundOk samples f = false := by
    simp only [quorumBoundOk, decide_eq_false_iff_not]; omega
  simp [allowByzantineQuorumClock, h]

/-- T11.2b Duplicate signer identifiers fail closed. -/
theorem T11_2_duplicate_signer_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hd : distinctSigners samples = false) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  simp [allowByzantineQuorumClock, hd]

/-- T11.2c Excessive configured skew (`maxSkew < deltaMax`) fails closed. -/
theorem T11_2_excessive_skew_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hover : maxSkew < deltaMax) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  have h : skewBounded deltaMax maxSkew = false := by
    simp only [skewBounded, decide_eq_false_iff_not]; dsimp only [Tick, SeqNum] at *; omega
  simp [allowByzantineQuorumClock, h]

/-- T11.2d Trimmed-core dispersion beyond `2 * maxSkew` (bimodal / extreme
    dispersion attack) fails closed. -/
theorem T11_2_dispersion_exceeded_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hdisp : 2 * maxSkew < trimmedDispersion samples f) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  have h : dispersionCapped samples f maxSkew = false := by
    simp only [dispersionCapped, decide_eq_false_iff_not]; dsimp only [Tick, SeqNum] at *; omega
  simp [allowByzantineQuorumClock, h]

/-- T11.2e Watermark lease expired relative to the median anchor fails closed. -/
theorem T11_2_expired_median_lease_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hexp : trimmedMedian samples + wm.leaseTtl + deltaMax < nowTick) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  have h := T10_1_skewLeaseFresh_expired_false (trimmedMedian samples) wm.leaseTtl nowTick deltaMax hexp
  simp [allowByzantineQuorumClock, h]

/-- T11.2f Median anchor in the future beyond `deltaMax` (premature anchor) fails closed. -/
theorem T11_2_future_median_anchor_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hfut : nowTick + deltaMax < trimmedMedian samples) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  have h := T10_1_skewLeaseFresh_future_false (trimmedMedian samples) wm.leaseTtl nowTick deltaMax hfut
  simp [allowByzantineQuorumClock, h]

/-- T11.2g Quorum heartbeat expired relative to the median anchor fails closed. -/
theorem T11_2_expired_median_heartbeat_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hexp : trimmedMedian samples + hb.hbTtl + deltaMax < nowTick) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  have h := T10_1_skewLeaseFresh_expired_false (trimmedMedian samples) hb.hbTtl nowTick deltaMax hexp
  simp [allowByzantineQuorumClock, h]

/-- T11.2h Stale watermark or heartbeat sequence fails closed. -/
theorem T11_2_stale_sequence_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hstale : wm.seq < minWmSeq ∨ hb.hbSeq < minHbSeq) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases hstale with h | h
  · have hm : watermarkMonotonic wm minWmSeq = false := by
      simp only [watermarkMonotonic, decide_eq_false_iff_not]; dsimp only [Tick, SeqNum] at *; omega
    simp [allowByzantineQuorumClock, hm]
  · have hm : heartbeatMonotonic hb minHbSeq = false := by
      simp only [heartbeatMonotonic, decide_eq_false_iff_not]; dsimp only [Tick, SeqNum] at *; omega
    simp [allowByzantineQuorumClock, hm]

/-- T11.2i Forged watermark signature or invalid quorum attestation fails closed. -/
theorem T11_2_forged_sig_or_quorum_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hforge : wm.sigValid = false ∨ hb.quorumValid = false) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  rcases hforge with h | h <;> simp [allowByzantineQuorumClock, h]

/-- T11.2j Post-revocation / stale provenance in any effective view fails closed. -/
theorem T11_2_stale_provenance_fail_closed
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest) (e : ProvEntry)
    (he : e ∈ d)
    (hstale : e.sourceEpoch < localView e.principal ∨ e.sourceEpoch < wm.epochs e.principal ∨
      e.sourceEpoch < hb.floor e.principal) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = false := by
  have hdom := T9_1_effectiveEclipseView_dominates localView wm hb
  have hbad : entryAllowed (effectiveEclipseView localView wm hb) clr e = false := by
    have hlt : e.sourceEpoch < effectiveEclipseView localView wm hb e.principal := by
      rcases hstale with h | h | h
      · exact Nat.lt_of_lt_of_le h (hdom.1 e.principal)
      · exact Nat.lt_of_lt_of_le h (hdom.2.1 e.principal)
      · exact Nat.lt_of_lt_of_le h (hdom.2.2 e.principal)
    simp only [entryAllowed, entryFresh, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; exact Nat.not_le_of_gt hlt
  have hall : d.all (entryAllowed (effectiveEclipseView localView wm hb) clr) = false := by
    rw [Bool.eq_false_iff]
    intro hall
    have := (List.all_eq_true.mp hall) e he
    rw [hbad] at this
    exact Bool.false_ne_true this
  simp [allowByzantineQuorumClock, hall]

/-- T11.2k Dispersion-Capped Lease Soundness / Noninterference: acceptance
    guarantees valid attestations, the Byzantine bound, distinct signers,
    policy-capped skew, capped trimmed-core dispersion, median-anchored
    drift-adjusted watermark and heartbeat freshness, monotonic sequences, and
    non-stale provenance in local, watermark and quorum views. -/
theorem T11_2_byzantine_quorum_noninterference
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hallow : allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = true) :
    wm.sigValid = true ∧
    hb.quorumValid = true ∧
    3 * f + 1 ≤ samples.length ∧
    distinctSigners samples = true ∧
    deltaMax ≤ maxSkew ∧
    trimmedDispersion samples f ≤ 2 * maxSkew ∧
    (trimmedMedian samples ≤ nowTick + deltaMax ∧ nowTick ≤ trimmedMedian samples + wm.leaseTtl + deltaMax) ∧
    (trimmedMedian samples ≤ nowTick + deltaMax ∧ nowTick ≤ trimmedMedian samples + hb.hbTtl + deltaMax) ∧
    minWmSeq ≤ wm.seq ∧
    minHbSeq ≤ hb.hbSeq ∧
    (∀ e ∈ d,
      localView e.principal ≤ e.sourceEpoch ∧
      wm.epochs e.principal ≤ e.sourceEpoch ∧
      hb.floor e.principal ≤ e.sourceEpoch) := by
  simp only [allowByzantineQuorumClock, Bool.and_eq_true, List.all_eq_true] at hallow
  rcases hallow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsig, hq⟩, hbnd⟩, hdist⟩, hsb⟩, hdisp⟩, hwf⟩, hhf⟩, hwm⟩, hhm⟩, hall⟩
  refine ⟨hsig, hq, ?_, hdist, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [quorumBoundOk] using hbnd
  · simpa [skewBounded] using hsb
  · simpa [dispersionCapped] using hdisp
  · simpa [skewLeaseFresh] using hwf
  · simpa [skewLeaseFresh] using hhf
  · simpa [watermarkMonotonic] using hwm
  · simpa [heartbeatMonotonic] using hhm
  · intro e he
    have heAll := hall e he
    simp only [entryAllowed, entryFresh, Bool.and_eq_true, decide_eq_true_eq] at heAll
    have hdom := T9_1_effectiveEclipseView_dominates localView wm hb
    exact ⟨Nat.le_trans (hdom.1 e.principal) heAll.1,
           Nat.le_trans (hdom.2.1 e.principal) heAll.1,
           Nat.le_trans (hdom.2.2 e.principal) heAll.1⟩

/-- T11.2l Honest-hull lease envelope: under the honest-hull condition, any
    accepted digest has its median anchor inside `[lo, hi]`, so the lease was
    issued no later than `hi + deltaMax` relative to the verifier and the
    verifier time is at most `hi + ttl + deltaMax`. -/
theorem T11_2_honest_hull_lease_envelope
    (nowTick deltaMax maxSkew f lo hi : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hbnd : quorumBoundOk samples f = true)
    (hh : honestHull samples f lo hi)
    (hallow : allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = true) :
    lo ≤ trimmedMedian samples ∧ trimmedMedian samples ≤ hi ∧
    lo ≤ nowTick + deltaMax ∧ nowTick ≤ hi + wm.leaseTtl + deltaMax := by
  have hbr := T11_1_honest_hull_bracketing samples f lo hi hbnd hh
  have hs := T11_2_byzantine_quorum_noninterference nowTick deltaMax maxSkew f samples localView wm hb
    minWmSeq minHbSeq clr d hallow
  refine ⟨hbr.1, hbr.2, ?_, ?_⟩
  · exact Nat.le_trans hbr.1 hs.2.2.2.2.2.2.1.1
  · have h1 := hs.2.2.2.2.2.2.1.2
    have h2 := hbr.2
    dsimp only [Tick] at *
    omega

/-! ### T11.3 — Honest-Quorum Completeness -/

/-- T11.3a Honest-Quorum Completeness: if `n ≥ 3f + 1`, signers are distinct,
    attestations are valid, `deltaMax ≤ maxSkew`, at least `n - f` honest
    timestamps lie in `[lo, hi]` with `hi ≤ lo + 2 * maxSkew`, the median-anchored
    leases are fresh, sequences are monotone and provenance admissible, then the
    dispersion cap holds automatically and the digest is accepted despite the
    (≤ f) arbitrary Byzantine timestamps. -/
theorem T11_3_honest_quorum_completeness
    (nowTick deltaMax maxSkew f lo hi : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hbnd : quorumBoundOk samples f = true)
    (hh : honestHull samples f lo hi)
    (hw : hi ≤ lo + 2 * maxSkew)
    (hsig : wm.sigValid = true)
    (hq : hb.quorumValid = true)
    (hdist : distinctSigners samples = true)
    (hcap : deltaMax ≤ maxSkew)
    (hwf : skewLeaseFresh (trimmedMedian samples) wm.leaseTtl nowTick deltaMax = true)
    (hhf : skewLeaseFresh (trimmedMedian samples) hb.hbTtl nowTick deltaMax = true)
    (hwm : minWmSeq ≤ wm.seq)
    (hhm : minHbSeq ≤ hb.hbSeq)
    (hprov : d.all (entryAllowed (effectiveEclipseView localView wm hb) clr) = true) :
    dispersionCapped samples f maxSkew = true ∧
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = true := by
  have hdisp := T11_1_dispersion_cap_of_honest_hull samples f lo hi maxSkew hbnd hh hw
  refine ⟨hdisp, ?_⟩
  have hsb : skewBounded deltaMax maxSkew = true := by simpa [skewBounded] using hcap
  have hwm' : watermarkMonotonic wm minWmSeq = true := by simpa [watermarkMonotonic] using hwm
  have hhm' : heartbeatMonotonic hb minHbSeq = true := by simpa [heartbeatMonotonic] using hhm
  simp [allowByzantineQuorumClock, hsig, hq, hbnd, hdist, hsb, hdisp, hwf, hhf, hwm', hhm', hprov]

/-- T11.3b Completeness with honest signers within `[t_true - maxSkew, t_true + maxSkew]`. -/
theorem T11_3_honest_skew_window_completeness
    (nowTick deltaMax maxSkew f tTrue : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d : Digest)
    (hbnd : quorumBoundOk samples f = true)
    (hh : honestHull samples f (tTrue - maxSkew) (tTrue + maxSkew))
    (hsig : wm.sigValid = true)
    (hq : hb.quorumValid = true)
    (hdist : distinctSigners samples = true)
    (hcap : deltaMax ≤ maxSkew)
    (hwf : skewLeaseFresh (trimmedMedian samples) wm.leaseTtl nowTick deltaMax = true)
    (hhf : skewLeaseFresh (trimmedMedian samples) hb.hbTtl nowTick deltaMax = true)
    (hwm : minWmSeq ≤ wm.seq)
    (hhm : minHbSeq ≤ hb.hbSeq)
    (hprov : d.all (entryAllowed (effectiveEclipseView localView wm hb) clr) = true) :
    dispersionCapped samples f maxSkew = true ∧
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d = true :=
  T11_3_honest_quorum_completeness nowTick deltaMax maxSkew f (tTrue - maxSkew) (tTrue + maxSkew)
    samples localView wm hb minWmSeq minHbSeq clr d hbnd hh (by dsimp only [Tick, SeqNum] at *; omega) hsig hq hdist hcap hwf hhf hwm hhm hprov

/-- T11.3c Zero false rejections under Byzantine outliers (concrete witnesses):
    `f = 1` Byzantine signer injecting `+large`, `-large`, or `+deltaMax`
    timestamps does not prevent acceptance of a valid fresh digest. -/
theorem T11_3_byzantine_outlier_liveness_witness :
    let localView : EpochVec := fun _ => 1
    let wm : LeasedWatermark :=
      { epochs := fun _ => 1, seq := 10, issuedAt := 96, leaseTtl := 20, sigValid := true }
    let hb : QuorumHeartbeat :=
      { floor := fun _ => 1, hbSeq := 10, attestedAt := 96, hbTtl := 20, quorumValid := true }
    let clr : ClearancePolicy := fun _ _ => Level.confidential
    let d : Digest := [{ principal := 0, label := Level.confidential, sourceEpoch := 1 }]
    allowByzantineQuorumClock 100 5 5 1 (honestQuorumWith 100000) localView wm hb 10 10 clr d = true ∧
    allowByzantineQuorumClock 100 5 5 1 (honestQuorumWith 0) localView wm hb 10 10 clr d = true ∧
    allowByzantineQuorumClock 100 5 5 1 (honestQuorumWith 101) localView wm hb 10 10 clr d = true := by
  decide

/-- T11.3d Digest Merge Equivalence for `allowByzantineQuorumClock`. -/
theorem T11_3_digest_merge_iff
    (nowTick deltaMax maxSkew f : Tick) (samples : List SignerSample) (localView : EpochVec)
    (wm : LeasedWatermark) (hb : QuorumHeartbeat) (minWmSeq minHbSeq : SeqNum)
    (clr : ClearancePolicy) (d1 d2 : Digest) :
    allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr (d1 ++ d2) = true ↔
      (allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d1 = true ∧
       allowByzantineQuorumClock nowTick deltaMax maxSkew f samples localView wm hb minWmSeq minHbSeq clr d2 = true) := by
  simp only [allowByzantineQuorumClock, Bool.and_eq_true, List.all_append]
  constructor
  · intro ⟨hpre, h1, h2⟩
    exact ⟨⟨hpre, h1⟩, ⟨hpre, h2⟩⟩
  · intro ⟨⟨hpre, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hpre, h1, h2⟩

end AC.ByzantineQuorumClock
