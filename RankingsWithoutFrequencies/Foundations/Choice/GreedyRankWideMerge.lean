module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBlock

@[expose] public section

/-! # Exact level and initial-list costs for grouped sorting -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

namespace WeakJoin

variable {V : Type*} [LinearOrder V] {a d : ℕ}

/-- The initial list uses one test per unordered pair in each bottom
block. At most the length minus one comparisons per level remain. -/
theorem order_lists_pairs (xs : List V) (size : xs.length ≤ a*2^d) :
    ∃ L : Finset (V × V), 2*L.card ≤ xs.length*(a-1) ∧
      ∃ T : (↥L → Bool) → QueryTree (V × V) Bool (List V),
        ∀ r : Equiv.Perm V,
          let U := T (code rankComparisonBit L r)
          Orders r xs d U ∧ U.depth (rankComparisonBit r) ≤ (xs.length-1)*d := by
  induction d generalizing xs with
  | zero =>
    obtain ⟨T,ok⟩ := order_block_pairs xs
    refine ⟨blockComparisons xs.toFinset,?_,T,fun r => ⟨ok r,?_⟩⟩
    · have h : xs.length ≤ a := by simpa using size
      rw [blockComparisons_card, Nat.choose_two_right]
      exact (Nat.mul_div_le _ _).trans
        (Nat.mul_le_mul (List.toFinset_card_le xs)
          (Nat.sub_le_sub_right ((List.toFinset_card_le xs).trans h) 1))
    · simpa using (ok r).cost
  | succ d ih =>
    rw [pow_succ,← mul_assoc] at size
    have cut : ∃ ys zs : List V, xs = ys ++ zs ∧ ys.length ≤ a*2^d ∧ zs.length ≤ a*2^d := by
      refine ⟨xs.take (a*2^d),xs.drop (a*2^d),(List.take_append_drop _ _).symm,?_,?_⟩
      · rw [List.length_take]
        omega
      · rw [List.length_drop]
        omega
    obtain ⟨ys,zs,rfl,ls,rs⟩ := cut
    obtain ⟨L,l,T,left⟩ := ih ys ls
    obtain ⟨R,r,U,right⟩ := ih zs rs
    have length : 2*(L ∪ R).card ≤ (ys ++ zs).length*(a-1) := by
      rw [List.length_append, Nat.add_mul]
      refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
      rw [Nat.mul_add]
      exact Nat.add_le_add l r
    let first (u : ↥(L ∪ R) → Bool) (i : ↥L) := u ⟨i.1, mem_union_left _ i.2⟩
    let second (u : ↥(L ∪ R) → Bool) (i : ↥R) := u ⟨i.1, mem_union_right _ i.2⟩
    refine ⟨L ∪ R,length,fun u => mergeAfter (T (first u)) (U (second u)),?_⟩
    intro π
    exact ⟨(left π).1.merge (right π).1,
      (left π).1.merge_depth (right π).1 (left π).2 (right π).2⟩

end WeakJoin

open WeakJoin

/-- Recovering a permutation from the final sorted list does not
require any additional oracle calls. -/
theorem greedyRankWideMerge (V : Type*) [Fintype V] [LinearOrder V] :
    GreedyRankWideMerge V := by
  intro a d size
  let names := (univ : Finset V).toList
  have len : names.length = Fintype.card V := by simp [names]
  obtain ⟨L,fit,T,order⟩ := order_lists_pairs (a := a) (d := d) names (len.le.trans size)
  obtain ⟨decode,read⟩ := decode_all V
  refine ⟨L,fit.trans_eq (by rw [len]),fun c => (T c).map decode,?_⟩
  intro r
  obtain ⟨h,cost⟩ := order r
  simp only [QueryTree.run_map, QueryTree.depth_map]
  refine ⟨read _ ?_ r h.ranked,cost.trans_eq (by rw [len])⟩
  exact fun i => h.perm.mem_iff.mpr (by simp [names])

end RankingsWithoutFrequencies.Foundations.Choice
