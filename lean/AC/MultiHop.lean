/-
  AC.MultiHop — Multi-Hop Summary Label Preservation & Provenance (AC-2 / H-02).

  Proves:
  * T2.1 (Multi-Hop Omission / Label-Collapse Counterexample):
    Under naiveDropLabel (which drops upstream source labels after a compression/omission
    hop), a 2-hop summary pipeline combining a Secret claim and a Public claim produces
    two secret-differing executions whose hop-2 output is labeled Public and admitted to
    a Public-cleared recipient, yet the recipient distinguishes the secret bit via a
    benign-looking omission/length difference.
  * T2.2 (Transitive Provenance-Join Preservation across Arbitrary Hop Depth k):
    Under joinProvenanceLabel (transitive foldl join Public across all contributing claims
    at every hop), the summary label upper-bounds every contributing claim at any hop
    depth k, is idempotent across re-summarization, preserves T1.4 lattice monotonicity,
    and guarantees that if any contributing claim exceeds recipient clearance c then
    allowRef denies delivery (preserving TINI across arbitrary multi-hop chains).

  Evidence grade: L (machine-checked by Lean 4, no admitted goals, no postulated declarations).
-/
import AC.Lattice
import AC.Ref

namespace AC.MultiHop

open AC.Level
open AC.Ref

/-- A provenance-carrying claim contributed by a principal. -/
structure Claim where
  sourceLabel : Level
  provenance : List Nat
  contentTag : Nat
  deriving DecidableEq, Repr

/-- One summarization hop aggregating zero or more claims. -/
structure SummaryHop where
  hopId : Nat
  claims : List Claim
  omittedCount : Nat
  deriving DecidableEq, Repr

/-- A multi-hop summary pipeline of arbitrary depth k = chain.length. -/
abbrev MultiHopChain := List SummaryHop

/-- Least upper bound of a list of confidentiality levels, seeded at Public. -/
def joinList (ls : List Level) : Level :=
  ls.foldl Level.join Level.pub

/-- Exact transitive join of all claims in a single hop. -/
def hopJoinLabel (h : SummaryHop) : Level :=
  joinList (h.claims.map Claim.sourceLabel)

/-- Policy 2: Transitive provenance-join label across an arbitrary multi-hop chain. -/
def joinProvenanceLabel (chain : MultiHopChain) : Level :=
  joinList (chain.map hopJoinLabel)

/-- Policy 1: Naive label propagation that drops/resets upstream source labels after
    any multi-hop compression or omission hop (k ≥ 2 or omittedCount > 0). -/
def naiveDropLabel : MultiHopChain → Level
  | [] => Level.pub
  | [h] => if h.omittedCount > 0 then Level.pub else hopJoinLabel h
  | _ :: _ :: _ => Level.pub

/-- Benign-looking observable summary metadata (e.g., digest length / item count)
    visible to the final recipient when a chain output is delivered. -/
def summaryObs (chain : MultiHopChain) : Nat :=
  chain.foldl (fun acc h => acc + h.claims.length - h.omittedCount) 0

/-- Helper: foldl join is monotone in its accumulator. -/
theorem foldl_join_monotone_acc {a b : Level} (ls : List Level) (h : leq a b = true) :
    leq (ls.foldl Level.join a) (ls.foldl Level.join b) = true := by
  induction ls generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    exact join_least (leq_trans h (leq_join_left b x)) (leq_join_right b x)

/-- Helper: the initial accumulator is always ≤ the foldl join result. -/
theorem leq_foldl_join_init (init : Level) (ls : List Level) :
    leq init (ls.foldl Level.join init) = true := by
  induction ls generalizing init with
  | nil => exact leq_refl init
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact leq_trans (leq_join_left init x) (ih (Level.join init x))

/-- Helper: foldl join distributes with an outer join on the left. -/
theorem foldl_join_shift (a : Level) (ls : List Level) :
    ls.foldl Level.join a = Level.join a (ls.foldl Level.join Level.pub) := by
  induction ls generalizing a with
  | nil =>
    cases a <;> decide
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (Level.join a x), ih (Level.join Level.pub x)]
    have hassoc : ∀ u v w : Level, Level.join (Level.join u v) w = Level.join u (Level.join v w) := by
      intro u v w; cases u <;> cases v <;> cases w <;> decide
    have hpub : Level.join Level.pub x = x := by cases x <;> decide
    rw [hpub, hassoc]

/-- Helper: joinList over list concatenation is the join of the two joinLists. -/
theorem joinList_append (xs ys : List Level) :
    joinList (xs ++ ys) = Level.join (joinList xs) (joinList ys) := by
  unfold joinList
  rw [List.foldl_append, foldl_join_shift]

/-- Helper: joinList of a singleton list is the element itself. -/
theorem joinList_singleton (x : Level) : joinList [x] = x := by
  cases x <;> decide

/-- Helper: join is idempotent. -/
theorem join_idem (a : Level) : Level.join a a = a := by
  cases a <;> decide

/-- Helper: every element of a list is ≤ joinList of that list. -/
theorem mem_leq_joinList {l : Level} {ls : List Level} (hm : l ∈ ls) :
    leq l (joinList ls) = true := by
  induction ls with
  | nil => cases hm
  | cons x xs ih =>
    have hstep : joinList (x :: xs) = Level.join x (joinList xs) := by
      unfold joinList
      simp only [List.foldl_cons]
      have hpub : Level.join Level.pub x = x := by cases x <;> decide
      rw [hpub, foldl_join_shift]
    rw [hstep]
    rcases List.mem_cons.mp hm with rfl | htail
    · exact leq_join_left l (joinList xs)
    · exact leq_trans (ih htail) (leq_join_right x (joinList xs))

/-- Helper: if every element of ls is ≤ c, then joinList ls ≤ c. -/
theorem joinList_leq_of_all {ls : List Level} {c : Level}
    (hall : ∀ l ∈ ls, leq l c = true) :
    leq (joinList ls) c = true := by
  induction ls with
  | nil =>
    cases c <;> decide
  | cons x xs ih =>
    have hstep : joinList (x :: xs) = Level.join x (joinList xs) := by
      unfold joinList
      simp only [List.foldl_cons]
      have hpub : Level.join Level.pub x = x := by cases x <;> decide
      rw [hpub, foldl_join_shift]
    rw [hstep]
    apply join_least
    · exact hall x (List.Mem.head xs)
    · exact ih (fun l hl => hall l (List.Mem.tail x hl))

/-! ## T2.1: Multi-Hop Omission / Label-Collapse Counterexample -/

/-- Principal 0's public claim (identical in both secret worlds). -/
def pubClaim : Claim :=
  { sourceLabel := Level.pub, provenance := [0], contentTag := 10 }

/-- Principal 1's secret claim (present in hop 1 of both worlds). -/
def secretClaim : Claim :=
  { sourceLabel := Level.secret, provenance := [1], contentTag := 99 }

/-- 2-hop chain when secret bit s = false: hop 1 ingests both claims; hop 2 omits 1 item. -/
def witnessChain0 : MultiHopChain :=
  [ { hopId := 1, claims := [pubClaim, secretClaim], omittedCount := 0 }
  , { hopId := 2, claims := [pubClaim], omittedCount := 1 } ]

/-- 2-hop chain when secret bit s = true: hop 1 ingests both claims; hop 2 omits 0 items. -/
def witnessChain1 : MultiHopChain :=
  [ { hopId := 1, claims := [pubClaim, secretClaim], omittedCount := 0 }
  , { hopId := 2, claims := [pubClaim], omittedCount := 0 } ]

/-- **Theorem T2.1 (Multi-Hop Omission / Label-Collapse Counterexample).**
    Under naiveDropLabel, there exist two 2-hop summary chains combining a Secret claim
    and a Public claim such that:
    1. Both chains have depth 2 and carry a Secret claim at hop 1;
    2. Both chains are labeled Public by naiveDropLabel and admitted to a Public recipient;
    3. Yet the Public recipient's observable summary output distinguishes the two chains. -/
theorem T2_1 :
    ∃ (c0 c1 : MultiHopChain),
      c0.length = 2 ∧
      c1.length = 2 ∧
      (∃ h ∈ c0, ∃ cl ∈ h.claims, cl.sourceLabel = Level.secret) ∧
      (∃ h ∈ c1, ∃ cl ∈ h.claims, cl.sourceLabel = Level.secret) ∧
      allow (naiveDropLabel c0) Level.pub = true ∧
      allow (naiveDropLabel c1) Level.pub = true ∧
      summaryObs c0 ≠ summaryObs c1 := by
  refine ⟨witnessChain0, witnessChain1, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · exact ⟨{ hopId := 1, claims := [pubClaim, secretClaim], omittedCount := 0 },
           List.Mem.head _, secretClaim, List.Mem.tail _ (List.Mem.head _), rfl⟩
  · exact ⟨{ hopId := 1, claims := [pubClaim, secretClaim], omittedCount := 0 },
           List.Mem.head _, secretClaim, List.Mem.tail _ (List.Mem.head _), rfl⟩
  · decide

/-- Companion to T2.1: naiveDropLabel violates transitive label preservation on witnessChain0,
    whereas joinProvenanceLabel assigns Level.secret and denies Public delivery. -/
theorem T2_1_join_blocks_witness :
    naiveDropLabel witnessChain0 = Level.pub ∧
    joinProvenanceLabel witnessChain0 = Level.secret ∧
    allow (joinProvenanceLabel witnessChain0) Level.pub = false ∧
    allow (joinProvenanceLabel witnessChain1) Level.pub = false := by
  decide

/-! ## T2.2: Transitive Provenance-Join Preservation across Arbitrary Hop Depth k -/

/-- Every claim in a hop has sourceLabel ≤ hopJoinLabel of that hop. -/
theorem claim_leq_hopJoinLabel {h : SummaryHop} {c : Claim} (hc : c ∈ h.claims) :
    leq c.sourceLabel (hopJoinLabel h) = true := by
  unfold hopJoinLabel
  exact mem_leq_joinList (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- **Core Preservation Lemma (Arbitrary Hop Depth k):**
    For any multi-hop chain of arbitrary depth k, every contributing claim c at any hop
    h ∈ chain satisfies c.sourceLabel ≤ joinProvenanceLabel chain. -/
theorem claim_in_chain_leq_summary_label {chain : MultiHopChain} {h : SummaryHop} {c : Claim}
    (hh : h ∈ chain) (hc : c ∈ h.claims) :
    leq c.sourceLabel (joinProvenanceLabel chain) = true := by
  have h1 : leq c.sourceLabel (hopJoinLabel h) = true := claim_leq_hopJoinLabel hc
  have h2 : leq (hopJoinLabel h) (joinProvenanceLabel chain) = true := by
    unfold joinProvenanceLabel
    exact mem_leq_joinList (List.mem_map.mpr ⟨h, hh, rfl⟩)
  exact leq_trans h1 h2

/-- Re-summarization hop: wraps the transitive provenance label of an existing chain
    into a fresh summary hop. -/
def resummarizeHop (nextHopId : Nat) (chain : MultiHopChain) : SummaryHop :=
  { hopId := nextHopId
  , claims := [{ sourceLabel := joinProvenanceLabel chain, provenance := [nextHopId], contentTag := 0 }]
  , omittedCount := 0 }

/-- **Idempotence of Re-Summarization (part of T2.2):**
    Re-summarizing a chain into a fresh hop preserves joinProvenanceLabel identically,
    and appending a re-summary hop to the chain also leaves joinProvenanceLabel unchanged. -/
theorem T2_2_idempotent (nextHopId : Nat) (chain : MultiHopChain) :
    joinProvenanceLabel [resummarizeHop nextHopId chain] = joinProvenanceLabel chain ∧
    joinProvenanceLabel (chain ++ [resummarizeHop nextHopId chain]) = joinProvenanceLabel chain := by
  have hhop : hopJoinLabel (resummarizeHop nextHopId chain) = joinProvenanceLabel chain := by
    unfold hopJoinLabel resummarizeHop
    simp only [List.map_cons, List.map_nil]
    exact joinList_singleton (joinProvenanceLabel chain)
  have hsingle : joinProvenanceLabel [resummarizeHop nextHopId chain] = joinProvenanceLabel chain := by
    unfold joinProvenanceLabel
    simp only [List.map_cons, List.map_nil, hhop]
    exact joinList_singleton (joinProvenanceLabel chain)
  refine ⟨hsingle, ?_⟩
  unfold joinProvenanceLabel
  rw [List.map_append, joinList_append]
  simp only [List.map_cons, List.map_nil, hhop, joinList_singleton]
  exact join_idem (joinProvenanceLabel chain)

/-- **Lattice Monotonicity across Multi-Hop Chains (preserving T1.4):**
    If every claim in chain₁ is bounded by joinProvenanceLabel chain₂ and clearance₁ ≥ clearance₂,
    then admitting chain₂ at clearance₂ implies admitting chain₁ at clearance₁. -/
theorem T2_2_monotone {chain₁ chain₂ : MultiHopChain} {clearance₁ clearance₂ : Level}
    (hdom : ∀ h ∈ chain₁, ∀ c ∈ h.claims, leq c.sourceLabel (joinProvenanceLabel chain₂) = true)
    (hc : leq clearance₂ clearance₁ = true)
    (hallow : allow (joinProvenanceLabel chain₂) clearance₂ = true) :
    allow (joinProvenanceLabel chain₁) clearance₁ = true := by
  have hle : leq (joinProvenanceLabel chain₁) (joinProvenanceLabel chain₂) = true := by
    unfold joinProvenanceLabel
    apply joinList_leq_of_all
    intro l hl
    rcases List.mem_map.mp hl with ⟨h, hh, rfl⟩
    unfold hopJoinLabel
    apply joinList_leq_of_all
    intro cl hcl
    rcases List.mem_map.mp hcl with ⟨c, hcMem, rfl⟩
    exact hdom h hh c hcMem
  exact T1_4 hle hc hallow

/-- **Theorem T2.2 (Transitive Provenance-Join Preservation & TINI Guarantee):**
    For any multi-hop chain of arbitrary depth k and any recipient clearance c:
    if ANY contributing claim at ANY hop h ∈ chain exceeds c (allow cl.sourceLabel c = false),
    then:
    1. allow (joinProvenanceLabel chain) c = false; and
    2. the canonical reference monitor allowRef [joinProvenanceLabel chain] c ... = false. -/
theorem T2_2 {chain : MultiHopChain} {h : SummaryHop} {cl : Claim} {clearance : Level}
    {inc useH : Bool} {ws : List AC.SenderLeak.World} {num den : Nat}
    (hh : h ∈ chain)
    (hcl : cl ∈ h.claims)
    (hdeny : allow cl.sourceLabel clearance = false) :
    allow (joinProvenanceLabel chain) clearance = false ∧
    allowRef [joinProvenanceLabel chain] clearance inc useH ws num den = false := by
  have hle : leq cl.sourceLabel (joinProvenanceLabel chain) = true :=
    claim_in_chain_leq_summary_label hh hcl
  have hallFalse : allow (joinProvenanceLabel chain) clearance = false := by
    cases hres : allow (joinProvenanceLabel chain) clearance
    · rfl
    · have hcontra : allow cl.sourceLabel clearance = true :=
        T1_4 hle (leq_refl clearance) hres
      rw [hdeny] at hcontra
      cases hcontra
  refine ⟨hallFalse, ?_⟩
  unfold allowRef labelsOk
  simp [hallFalse]

/-- Delivery semantics for a multi-hop summary chain under joinProvenanceLabel. -/
def deliverChain (clearance : Level) (chain : MultiHopChain) : Option Nat :=
  if allow (joinProvenanceLabel chain) clearance then some (summaryObs chain) else none

/-- **T2.2 TINI Corollary:**
    Any two multi-hop chains that each contain at least one claim above clearance c
    both produce identical observable output (none) to a recipient cleared at c,
    regardless of hop depth k or omission counts. -/
theorem T2_2_high_chains_indistinguishable {c0 c1 : MultiHopChain} {clearance : Level}
    {h0 h1 : SummaryHop} {cl0 cl1 : Claim}
    (hh0 : h0 ∈ c0) (hcl0 : cl0 ∈ h0.claims) (hd0 : allow cl0.sourceLabel clearance = false)
    (hh1 : h1 ∈ c1) (hcl1 : cl1 ∈ h1.claims) (hd1 : allow cl1.sourceLabel clearance = false) :
    deliverChain clearance c0 = deliverChain clearance c1 := by
  have ha0 := (T2_2 (inc := false) (useH := false) (ws := []) (num := 1) (den := 2) hh0 hcl0 hd0).1
  have ha1 := (T2_2 (inc := false) (useH := false) (ws := []) (num := 1) (den := 2) hh1 hcl1 hd1).1
  simp [deliverChain, ha0, ha1]

end AC.MultiHop
