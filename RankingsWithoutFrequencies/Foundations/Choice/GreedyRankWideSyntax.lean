module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideReports
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbes
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Removing diagonal and repeated orientations in adaptive strategies -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch

/-- Replace every old test by at most one new test determining its
answer. Querying the union of the replacements preserves both the width
and number of queries. A constant test requires no replacement. -/
theorem Solves.of_single_test {X I J O : Type*} {w : X → I → Bool} {v : X → J → Bool}
    {W : Set (Finset X)} {good : Finset X → O → Prop} {t q : ℕ}
    (plan : Solves w W good t q)
    (single : ∀ i, ∃ S : Finset J, S.card ≤ 1 ∧
      ∀ x y, (∀ j ∈ S, v x j = v y j) → w x i = w y i) :
    Solves v W good t q := by
  choose D size bit using single
  let F := fun S : Finset I => S.biUnion D
  have len (S) : (F S).card ≤ S.card := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (s := S) (fun i _ => size i)).trans_eq (by simp)
  have determines (S : Finset I) (A B : Finset X)
      (eq : reply v A (F S) = reply v B (F S)) : reply w A S = reply w B S := by
    have sub (C E : Finset X) (same : reply v C (F S) = reply v E (F S)) :
        reply w C S ⊆ reply w E S := by
      rintro g ⟨x,hx,hg⟩
      obtain ⟨z,hz,agree⟩ := match_word same hx
      refine ⟨z,hz,fun i hi => Eq.trans (bit i _ _ ?_) (hg i hi)⟩
      exact fun j hj => agree j (mem_biUnion.mpr ⟨i,hi,hj⟩)
    exact Set.Subset.antisymm (sub A B eq) (sub B A eq.symm)
  obtain ⟨T,cost,ok⟩ := plan
  obtain ⟨U,safe,keep⟩ := translate_tree (reply w) (reply v) F len determines T t q
  exact ⟨U,safe,fun A ha => (keep A (cost _).1 (cost _).2).symm ▸ ok A ha⟩

variable {V O : Type*} [LinearOrder V] {P : V × V → Prop}

/-- A strict ordered pair asks whether the first name wins its
two-name menu. -/
theorem rankStrictBit_eq_true (r : Equiv.Perm V) (p : {i // P i})
    (distinct : p.1.1 ≠ p.1.2) :
    rankStrictBit P r p = true ↔
      rankMenuChoice r (rankPairMenu p.1.1 p.1.2) = p.1.1 := by
  have swap : rankPairMenu p.1.1 p.1.2 = rankPairMenu p.1.2 p.1.1 := by
    apply Subtype.ext
    exact pair_comm _ _
  rw [swap,rankMenuChoice_pair_eq_right_iff]
  simp [rankStrictBit, lt_iff_le_and_ne, r.injective.ne distinct.symm]

/-- Any set of legal orientations covering every distinct pair gives
the same attainable budgets. Diagonal tests are constant, and a single
strict bit determines the answers to both orientations of a pair. -/
theorem strict_rank_budget (orient : ∀ a b : V, a ≠ b → P (a,b) ∨ P (b,a))
    (W : Set (Finset (Equiv.Perm V))) (good : Finset (Equiv.Perm V) → O → Prop)
    (t q : ℕ) :
    Solves rankComparisonBit W good t q ↔ ProfileSolves (rankStrictBit P) W good t q := by
  rw [← weakBatchProfileEquivalence]
  constructor
  · intro plan
    apply plan.of_single_test
    rintro ⟨a,b⟩
    by_cases same : a = b
    · exact ⟨∅,by simp,fun _ _ _ => by simp [rankComparisonBit,same]⟩
    rcases orient a b same with allowed | allowed
    · let p : {i // P i} := ⟨(a,b),allowed⟩
      refine ⟨{p},by simp,?_⟩
      intro r s agree
      have h : r b < r a ↔ s b < s a := by
        simpa [p,rankStrictBit] using agree p (mem_singleton_self _)
      simpa [rankComparisonBit] using not_congr h
    · let p : {i // P i} := ⟨(b,a),allowed⟩
      refine ⟨{p},by simp,?_⟩
      intro r s agree
      have h : r a < r b ↔ s a < s b := by
        simpa [p,rankStrictBit] using agree p (mem_singleton_self _)
      simpa [rankComparisonBit,lt_iff_le_and_ne,r.injective.ne same,s.injective.ne same] using h
  · intro plan
    apply plan.of_single_test
    rintro ⟨⟨a,b⟩,allowed⟩
    refine ⟨{(a,b)},by simp,?_⟩
    intro r s agree
    have h : r a ≤ r b ↔ s a ≤ s b := by
      simpa [rankComparisonBit] using agree (a,b) (mem_singleton_self _)
    simpa [rankStrictBit] using not_congr h

/-- The equivalence preserves the exact least budget whenever it
exists. This also covers objectives other than exact recovery. -/
theorem strict_rank_least (orient : ∀ a b : V, a ≠ b → P (a,b) ∨ P (b,a))
    (W : Set (Finset (Equiv.Perm V))) (good : Finset (Equiv.Perm V) → O → Prop)
    (t q : ℕ) :
    IsLeast {j | Solves rankComparisonBit W good t j} q ↔
      IsLeast {j | ProfileSolves (rankStrictBit P) W good t j} q := by
  have eq : {j | Solves rankComparisonBit W good t j} =
      {j | ProfileSolves (rankStrictBit P) W good t j} :=
    Set.ext fun j => strict_rank_budget orient W good t j
  rw [eq]

end WeakBatch

open WeakBatch

/-- Both the distinct ordered-pair convention and the convention
with only the increasing orientation preserve every budget, including
width zero and depth zero. -/
theorem greedyRankWideSyntax {V O : Type*} [LinearOrder V] : GreedyRankWideSyntax V O := by
  intro W good t q
  exact ⟨strict_rank_budget (fun _ _ h => Or.inl h) W good t q,
    strict_rank_budget (fun _ _ h => lt_or_gt_of_ne h) W good t q⟩

end RankingsWithoutFrequencies.Foundations.Choice
