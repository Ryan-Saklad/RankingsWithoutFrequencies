module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSortStatement
public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTreeLemmas
public import Mathlib.Data.List.Sort

/-! # Merging two lists by an individual comparison decision tree -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakJoin

variable {V : Type*}

/-- Compare the heads of the remaining lists until one list is empty
or the comparison budget runs out. -/
def mergeTree : ℕ → List V → List V → QueryTree (V × V) Bool (List V)
  | 0, xs, ys => .done (xs ++ ys)
  | _+1, [], ys => .done ys
  | _+1, x::xs, [] => .done (x::xs)
  | m+1, x::xs, y::ys => .ask (x, y) fun b =>
      if b then (mergeTree m xs (y::ys)).map (x :: ·)
      else (mergeTree m (x::xs) ys).map (y :: ·)

theorem mergeTree_depth (m : ℕ) (xs ys : List V) (v : V × V → Bool) :
    (mergeTree m xs ys).depth v ≤ m := by
  induction m generalizing xs ys with
  | zero => exact le_rfl
  | succ m ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      cases ys with
      | nil => exact Nat.zero_le _
      | cons y ys =>
        rw [mergeTree]
        simp only [QueryTree.depth, QueryTree.queries_ask, List.length_cons]
        split <;> rw [QueryTree.queries_map] <;> exact Nat.succ_le_succ (ih _ _)

variable [LinearOrder V]

/-- With enough comparisons to consume all elements, merging preserves
all the names and puts them in nondecreasing rank. -/
theorem mergeTree_order (r : Equiv.Perm V) (xs ys : List V)
    (left : xs.Pairwise (fun a b => r a ≤ r b))
    (right : ys.Pairwise (fun a b => r a ≤ r b))
    {m : ℕ} (fuel : xs.length + ys.length ≤ m) :
    let out := (mergeTree m xs ys).run (rankComparisonBit r)
    out.Perm (xs ++ ys) ∧ out.Pairwise (fun a b => r a ≤ r b) := by
  dsimp only
  induction m generalizing xs ys with
  | zero =>
    have x : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have y : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [x, y, mergeTree]
  | succ m ih =>
    cases xs with
    | nil => simpa [mergeTree] using right
    | cons x xs =>
      cases ys with
      | nil => simpa [mergeTree] using left
      | cons y ys =>
        simp only [List.length_cons] at fuel
        obtain ⟨xle, l⟩ := List.pairwise_cons.mp left
        obtain ⟨yle, h⟩ := List.pairwise_cons.mp right
        simp only [mergeTree, QueryTree.run_ask]
        split
        · rename_i bit
          have xy : r x ≤ r y := by simpa [rankComparisonBit] using bit
          obtain ⟨perm, sorted⟩ := ih xs (y::ys) l right (by simp; omega)
          rw [QueryTree.run_map]
          refine ⟨perm.cons x, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
          intro z hz
          rcases List.mem_append.mp (perm.mem_iff.mp hz) with hx | hy
          · exact xle z hx
          rcases List.mem_cons.mp hy with rfl | tail
          · exact xy
          · exact xy.trans (yle z tail)
        · rename_i bit
          have yx : r y ≤ r x := (lt_of_not_ge (by simpa [rankComparisonBit] using bit)).le
          obtain ⟨perm, sorted⟩ := ih (x::xs) ys left h (by simp; omega)
          rw [QueryTree.run_map]
          refine ⟨(perm.cons y).trans List.perm_middle.symm,
            List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
          intro z hz
          rcases List.mem_append.mp (perm.mem_iff.mp hz) with hx | hy
          · rcases List.mem_cons.mp hx with rfl | tail
            · exact yx
            · exact yx.trans (xle z tail)
          · exact yle z hy

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
