module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideColumns
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuWinCounts
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Win counts for variable comparisons

The degree bound of Fredman and of Manber and Tompa counts acyclic
orientations by their indegrees (Brown and Sagan, Section 5). Here an
edge is an indexed pair and its winner receives a point. The result
allows repeated comparisons, opposite pairs and repeated names.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakBatch

open Finset
open scoped Classical

variable {V I J P : Type*} [Fintype V] [LinearOrder V]

/-- Comparison outcomes of a single ranking on an indexed family of pairs
are encoded by scores bounded by the endpoint counts. Their total capacity
is twice the number of comparisons. -/
theorem pair_score_code [Fintype I] (edges : I → V × V) :
    ∃ d : V → ℕ, (∑ v, d v) = 2 * Fintype.card I ∧
      ∃ u : Equiv.Perm V → ∀ v, Fin (d v + 1),
        ∀ r s, u r = u s → ∀ i,
          rankComparisonBit r (edges i) = rankComparisonBit s (edges i) := by
  let left := fun i => (edges i).1
  let right := fun i => (edges i).2
  let menus := fun i => rankPairMenu (left i) (right i)
  let wins := fun (r : Equiv.Perm V) i => rankMenuChoice r (menus i)
  let d (v : V) := rankMenuWinCounts left v + rankMenuWinCounts right v
  have total (f : I → V) : ∑ v, rankMenuWinCounts f v = Fintype.card I := by
    simp only [rankMenuWinCounts_eq_card_filter]
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have bound (r : Equiv.Perm V) (v : V) : rankMenuWinCounts (wins r) v ≤ d v := by
    simp only [d, rankMenuWinCounts_eq_card_filter]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    have hv := (mem_filter.mp hi).2
    have atEdge : wins r i ∈ (menus i).1 := (rankMenuChoice_wins r (menus i)).1
    rw [hv] at atEdge
    simp only [menus,rankPairMenu,mem_insert,mem_singleton] at atEdge
    simpa only [mem_union,mem_filter,mem_univ,true_and] using
      (atEdge.imp Eq.symm Eq.symm)
  let u (r : Equiv.Perm V) (v : V) : Fin (d v + 1) :=
    ⟨rankMenuWinCounts (wins r) v, Nat.lt_succ_of_le (bound r v)⟩
  refine ⟨d, by simp only [d,sum_add_distrib,total,two_mul], u, ?_⟩
  intro r s eq i
  have scores : rankMenuWinCounts (wins r) = rankMenuWinCounts (wins s) :=
    funext fun v => congrArg Fin.val (congrFun eq v)
  have same : wins r = wins s :=
    rankMenuWinCounts_injOn menus ⟨r,rfl⟩ ⟨s,rfl⟩ scores
  rw [rankComparisonBit,rankComparisonBit,decide_eq_decide,
    ← rankMenuChoice_pair_eq_right_iff,← rankMenuChoice_pair_eq_right_iff]
  exact iff_of_eq (congrArg (fun a => a = right i) (congrFun same i))

/-- For a product of ranking classes, one score per class and name
determines the full weak reply. The sum of the upper bounds on the scores
is at most twice the batch width. Fixed rankings may also be present. -/
theorem SingleVariable.score_code [Fintype J] {r : J → P → Equiv.Perm V}
    (unique : SingleVariable rankComparisonBit r) (Z : Finset (Equiv.Perm V))
    (S : Finset (V × V)) :
    ∃ d : J × V → ℕ, (∑ a, d a) ≤ 2*S.card ∧
      ∃ u : (J → P) → ∀ a, Fin (d a + 1),
        ∀ c e, u c = u e → reply rankComparisonBit (choicePopulation r Z c) S =
          reply rankComparisonBit (choicePopulation r Z e) S := by
  let M := variableTests rankComparisonBit r S
  choose d sizes choices using
    fun j => pair_score_code (fun i : ↥(M j) => i.val)
  choose v reads using choices
  let u (c : J → P) (a : J × V) := v a.1 (r a.1 (c a.1)) a.2
  refine ⟨fun a => d a.1 a.2,?_,u,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [sizes,Fintype.card_coe,← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (unique.card_variableTests S)
  · intro c e eq
    refine choicePopulation_reply _ _ _ _ ?_
    intro j i hi
    exact reads j _ _ (funext fun a => congrFun eq (j,a)) ⟨i,hi⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakBatch
