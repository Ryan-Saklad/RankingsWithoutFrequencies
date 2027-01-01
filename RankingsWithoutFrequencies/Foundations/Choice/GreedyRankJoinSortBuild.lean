module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSortMerge

/-! # A common comparison list followed by balanced merge levels -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakJoin

variable {V : Type*}

variable [LinearOrder V] {xs ys : List V} {r : Equiv.Perm V} {d t : ℕ}

/-- A single individual run returns all input names in rank order and
uses at most d comparisons per name in total. -/
structure Orders (r : Equiv.Perm V) (xs : List V) (d : ℕ)
    (T : QueryTree (V × V) Bool (List V)) : Prop where
  perm : (T.run (rankComparisonBit r)).Perm xs
  ranked : (T.run (rankComparisonBit r)).Pairwise (fun a b => r a ≤ r b)
  cost : T.depth (rankComparisonBit r) ≤ xs.length*d

/-- Sort both children in succession and then merge their answers. -/
def mergeAfter (T U : QueryTree (V × V) Bool (List V)) :
    QueryTree (V × V) Bool (List V) :=
  T.bind fun a => U.bind fun b => mergeTree (a.length+b.length) a b

theorem Orders.merge {T U : QueryTree (V × V) Bool (List V)}
    (left : Orders r xs d T) (right : Orders r ys d U) :
    Orders r (xs ++ ys) (d+1) (mergeAfter T U) := by
  let a := T.run (rankComparisonBit r)
  let b := U.run (rankComparisonBit r)
  obtain ⟨perm, ordered⟩ := mergeTree_order r a b left.ranked right.ranked le_rfl
  have joined : (a ++ b).Perm (xs ++ ys) := left.perm.append right.perm
  constructor
  · simp only [mergeAfter, QueryTree.run_bind]
    exact perm.trans joined
  · simp only [mergeAfter, QueryTree.run_bind]
    exact ordered
  · simp only [mergeAfter, QueryTree.depth_bind]
    have merge := mergeTree_depth (a.length+b.length) a b (rankComparisonBit r)
    have one := left.cost
    have two := right.cost
    have count : a.length+b.length = xs.length+ys.length := by
      exact congrArg₂ (· + ·) left.perm.length_eq right.perm.length_eq
    change T.depth (rankComparisonBit r) + (U.depth (rankComparisonBit r) +
      (mergeTree (a.length+b.length) a b).depth (rankComparisonBit r)) ≤ _
    rw [List.length_append, Nat.mul_succ, Nat.add_mul]
    omega

/-- All comparisons internal to a bottom list determine its sorted
order. Inconsistent reports may be assigned any continuation. -/
theorem order_block (xs : List V) :
    let L := xs.toFinset ×ˢ xs.toFinset
    ∃ T : (↥L → Bool) → QueryTree (V × V) Bool (List V),
      ∀ r : Equiv.Perm V, Orders r xs 0 (T (code rankComparisonBit L r)) := by
  let L := xs.toFinset ×ˢ xs.toFinset
  have select (u : ↥L → Bool) :
      ∃ T : QueryTree (V × V) Bool (List V),
        ∀ r : Equiv.Perm V, code rankComparisonBit L r = u → Orders r xs 0 T := by
    by_cases live : ∃ s, code rankComparisonBit L s = u
    case neg => exact ⟨.done xs, fun r eq => (live ⟨r, eq⟩).elim⟩
    obtain ⟨s, hs⟩ := live
    let cmp := fun x y => decide (s x ≤ s y)
    let out := xs.mergeSort cmp
    have perm : out.Perm xs := List.mergeSort_perm xs cmp
    have ranked : out.Pairwise (fun a b => s a ≤ s b) := by
      simpa [cmp] using List.pairwise_mergeSort (le := cmp)
        (fun a b c => by simpa [cmp] using le_trans)
        (fun a b => by simpa [cmp] using le_total (s a) (s b)) xs
    refine ⟨.done out, fun r eq => ⟨perm, ?_, Nat.zero_le _⟩⟩
    refine ranked.imp_of_mem ?_
    intro a b ha hb hab
    have inside : (a,b) ∈ L := mem_product.mpr
      ⟨List.mem_toFinset.mpr (perm.mem_iff.mp ha), List.mem_toFinset.mpr (perm.mem_iff.mp hb)⟩
    have bit := congrFun (hs.trans eq.symm) ⟨(a,b), inside⟩
    have same : s a ≤ s b ↔ r a ≤ r b := by simpa [WeakBatch.code, rankComparisonBit] using bit
    exact same.mp hab
  choose T ok using select
  exact ⟨T, fun r => ok _ r rfl⟩

/-- Recursively partition a list into blocks of size at most t. The
initial query set is the union of all within-block tests. At d merge
levels the individual tree needs at most d times the input length. -/
theorem order_lists (xs : List V) (size : xs.length ≤ t*2^d) :
    ∃ L : Finset (V × V), L.card ≤ xs.length*t ∧
      ∃ T : (↥L → Bool) → QueryTree (V × V) Bool (List V),
        ∀ r : Equiv.Perm V, Orders r xs d (T (code rankComparisonBit L r)) := by
  induction d generalizing xs with
  | zero =>
    refine ⟨xs.toFinset ×ˢ xs.toFinset, ?_, order_block xs⟩
    rw [card_product]
    have short : xs.length ≤ t := by simpa using size
    exact Nat.mul_le_mul (List.toFinset_card_le xs) ((List.toFinset_card_le xs).trans short)
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at size
    have cut : ∃ ys zs : List V, xs = ys ++ zs ∧ ys.length ≤ t*2^d ∧ zs.length ≤ t*2^d := by
      refine ⟨xs.take (t*2^d), xs.drop (t*2^d), (List.take_append_drop _ _).symm, ?_, ?_⟩
      · rw [List.length_take]
        omega
      · rw [List.length_drop]
        omega
    obtain ⟨ys, zs, rfl, left, right⟩ := cut
    obtain ⟨L, l, T, one⟩ := ih ys left
    obtain ⟨R, r, U, two⟩ := ih zs right
    have length : (L ∪ R).card ≤ (ys ++ zs).length*t := by
      rw [List.length_append, Nat.add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add l r)
    let first (u : ↥(L ∪ R) → Bool) (i : ↥L) := u ⟨i.1, mem_union_left _ i.2⟩
    let second (u : ↥(L ∪ R) → Bool) (i : ↥R) := u ⟨i.1, mem_union_right _ i.2⟩
    exact ⟨L ∪ R, length, fun u => mergeAfter (T (first u)) (U (second u)),
      fun π => (one π).merge (two π)⟩

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
