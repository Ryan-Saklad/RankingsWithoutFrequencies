module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideMergeStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSortDecode

@[expose] public section

/-! # One orientation per pair and the exact cost of a merge -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

variable {V : Type*}

/-- A merge stops without a query as soon as one side is empty.
Even unbounded fuel therefore permits at most m+n−1 comparisons. -/
theorem mergeTree_depth_names (m : ℕ) (xs ys : List V) (v : V × V → Bool) :
    (mergeTree m xs ys).depth v ≤ xs.length + ys.length - 1 := by
  induction m generalizing xs ys with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      cases ys with
      | nil => exact Nat.zero_le _
      | cons y ys =>
        rw [mergeTree]
        simp only [QueryTree.depth, QueryTree.queries_ask, List.length_cons]
        split <;> rw [QueryTree.queries_map]
        · have h := ih xs (y :: ys)
          simp only [QueryTree.depth,List.length_cons] at h
          omega
        · have h := ih (x :: xs) ys
          simp only [QueryTree.depth,List.length_cons] at h
          omega

variable [LinearOrder V] {xs ys : List V} {r : Equiv.Perm V} {d : ℕ}

/-- Saving the final comparison persists across an arbitrary number
of possibly unbalanced merge levels. -/
theorem Orders.merge_depth {T U : QueryTree (V × V) Bool (List V)}
    (left : Orders r xs d T) (right : Orders r ys d U)
    (one : T.depth (rankComparisonBit r) ≤ (xs.length-1)*d)
    (two : U.depth (rankComparisonBit r) ≤ (ys.length-1)*d) :
    (mergeAfter T U).depth (rankComparisonBit r) ≤ ((xs ++ ys).length-1)*(d+1) := by
  let v := rankComparisonBit r
  let a := T.run v
  let b := U.run v
  have count : a.length+b.length = xs.length+ys.length :=
    congrArg₂ (· + ·) left.perm.length_eq right.perm.length_eq
  have final := (mergeTree_depth_names (a.length+b.length) a b v).trans_eq
    (congrArg (· - 1) count)
  have prior := (Nat.add_le_add one two).trans
    (show (xs.length-1)*d + (ys.length-1)*d ≤ (xs.length+ys.length-1)*d by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega))
  simp only [mergeAfter, QueryTree.depth_bind, List.length_append, Nat.mul_succ]
  rw [← Nat.add_assoc]
  exact Nat.add_le_add prior final

/-- For any finite block take just the increasing pairs according
to the ambient order of names. -/
def blockComparisons (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2)

theorem blockComparisons_card (S : Finset V) :
    (blockComparisons S).card = S.card.choose 2 := card_product_filter_lt

/-- A report on the increasing pairs determines all comparisons in
the block, including the constant diagonal. -/
theorem blockComparisons_complete (S : Finset V) {r s : Equiv.Perm V}
    (eq : code rankComparisonBit (blockComparisons S) r =
      code rankComparisonBit (blockComparisons S) s) :
    code rankComparisonBit (S ×ˢ S) r = code rankComparisonBit (S ×ˢ S) s := by
  have forward (a c : V) (ha : a ∈ S) (hc : c ∈ S) (h : a < c) :
      r a ≤ r c ↔ s a ≤ s c := by
    have bit := congrFun eq ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,h⟩⟩
    simpa [WeakBatch.code,rankComparisonBit] using bit
  funext ⟨⟨a,c⟩,h⟩
  obtain ⟨ha,hc⟩ := mem_product.mp h
  simp only [WeakBatch.code,rankComparisonBit,decide_eq_decide]
  rcases lt_trichotomy a c with lt | rfl | gt
  · exact forward a c ha hc lt
  · simp
  · simpa [not_le, lt_iff_le_and_ne, r.injective.ne gt.ne.symm, s.injective.ne gt.ne.symm]
      using not_congr (forward c a hc ha gt)

/-- The zero-depth block sorter needs only one orientation of each
comparison. Its complete input is reconstructed on feasible words. -/
theorem order_block_pairs (xs : List V) :
    let L := blockComparisons xs.toFinset
    ∃ T : (↥L → Bool) → QueryTree (V × V) Bool (List V),
      ∀ r : Equiv.Perm V, Orders r xs 0 (T (code rankComparisonBit L r)) := by
  obtain ⟨T,ok⟩ := order_block xs
  let f := code rankComparisonBit (blockComparisons xs.toFinset)
  let g := code rankComparisonBit (xs.toFinset ×ˢ xs.toFinset)
  refine ⟨fun u => T (g (Function.invFun f u)),?_⟩
  intro r
  have eq : f (Function.invFun f (f r)) = f r :=
    Function.invFun_eq ⟨r,rfl⟩
  have same : g (Function.invFun f (f r)) = g r := blockComparisons_complete _ eq
  change Orders r xs 0 (T (g (Function.invFun f (f r))))
  rw [same]
  exact ok r

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
