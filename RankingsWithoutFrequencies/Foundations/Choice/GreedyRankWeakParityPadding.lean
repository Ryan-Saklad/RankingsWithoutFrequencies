module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakParityPaddingStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidth
import Mathlib.Tactic.IntervalCases

/-! # Common padding of two disjoint populations -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- Extend any disjoint equal-size collision to a given population size,
keeping the two private sets exactly as they were. -/
theorem SameWeakPatterns.pad_disjoint {X I : Type*} [DecidableEq X] [Fintype X]
    {w : X → I → Bool} {A B : Finset X} {k t : ℕ} (h : SameWeakPatterns w t A B)
    (dis : Disjoint A B) (sz : A.card = B.card)
    (lo : A.card ≤ k) (hi : k+B.card ≤ Fintype.card X) :
    ∃ C D : Finset X, SameWeakPatterns w t C D ∧ C.card = k ∧ D.card = k ∧
      C \ D = A ∧ D \ C = B := by
  obtain ⟨P,sub,size⟩ := exists_subset_card_eq (show k-A.card ≤ (A ∪ B)ᶜ.card by
    rw [card_compl,card_union_of_disjoint dis]
    omega)
  have left : Disjoint A P := disjoint_left.mpr fun _ ha hp =>
    mem_compl.mp (sub hp) (mem_union_left _ ha)
  have right : Disjoint B P := disjoint_left.mpr fun _ hb hp =>
    mem_compl.mp (sub hp) (mem_union_right _ hb)
  have diff {U W : Finset X} (apart : Disjoint U W) (fresh : Disjoint U P) :
      (U ∪ P) \ (W ∪ P) = U := by
    ext x
    rw [mem_sdiff,mem_union,mem_union]
    exact ⟨fun h => h.1.resolve_right fun hp => h.2 (.inr hp),
      fun hu => ⟨.inl hu, fun h => h.elim (disjoint_left.mp apart hu)
        (disjoint_left.mp fresh hu)⟩⟩
  refine ⟨_,_,h.union_right P,?_,?_,diff dis left,diff dis.symm right⟩
  · rw [card_union_of_disjoint left,size]
    omega
  · rw [card_union_of_disjoint right,size]
    omega

/-- A simultaneous parity exchange of `2^t` rankings persists throughout
the entire feasible size interval. -/
theorem greedyRankWeakParityPadding {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakParityPadding V := by
  intro t room exchange
  have padded (k : ℕ) (lo : 2^t ≤ k) (hi : k+2^t ≤ Nat.factorial (Fintype.card V)) :
      exchange k := by
    obtain ⟨A,B,a,b,dis,_,same⟩ := (greedyRankFiniteWidthExamples t room).2.1
    obtain ⟨C,D,he,hc,hd,left,right⟩ := SameWeakPatterns.pad_disjoint same dis
      (a.trans b.symm) (a.trans_le lo) (by rw [b,Fintype.card_perm]; exact hi)
    exact ⟨C,D,he,hc,hd,by rw [left,a],by rw [right,b]⟩
  refine ⟨padded,fun lo hi => padded _ ?_ (le_trans ?_ (Nat.factorial_le room))⟩
  · rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl <;> decide
  · rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl <;> decide

/-- Exact arithmetic conditions for the nonempty interval of sufficient
widths below the uniform threshold. -/
theorem WeakJoin.narrowWidthInterval : WeakJoin.NarrowWidthInterval := by
  intro n k hn
  have e (v : ℕ) : (∃ t, n-1 ≤ t ∧ t < v) ↔ ¬ v ≤ n-1 :=
    ⟨fun ⟨_,h,h'⟩ => (h.trans_lt h').not_ge, fun h => ⟨_,le_rfl,lt_of_not_ge h⟩⟩
  rw [e,e,WeakJoin.knownWidth_le_iff,WeakJoin.capWidth_le_iff]
  omega

/-- Beyond eight the bit length is strictly below both weak thresholds. -/
theorem WeakJoin.widthBitLength : WeakJoin.WidthBitLength := by
  intro k hk
  by_cases hl : 9 ≤ k
  · have pow (j : ℕ) (hj : 4 ≤ j) : 2*j+2 < 2^j := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j h ih => rw [pow_succ]; omega
    have low : Nat.log 2 k < (k-1)/2 :=
      (Nat.log_lt_iff_lt_pow (by decide) (show k ≠ 0 by omega)).mpr
        ((show k ≤ 2*((k-1)/2)+2 by omega).trans_lt (pow _ (by omega)))
    unfold WeakJoin.knownWidth WeakJoin.capWidth
    rw [ite_eq_right (show ¬k ≤ 4 by omega),ite_eq_right (show ¬k ≤ 2 by omega)]
    have gap : Nat.log 2 k + 1 < (k+1)/2 := by omega
    have gap' : Nat.log 2 k + 1 < k-1 := by omega
    exact ⟨iff_of_false gap.ne' (by omega), iff_of_false gap'.ne' (by omega),
      fun _ => rfl, fun _ => rfl⟩
  interval_cases k <;> decide +kernel

end RankingsWithoutFrequencies.Foundations.Choice
