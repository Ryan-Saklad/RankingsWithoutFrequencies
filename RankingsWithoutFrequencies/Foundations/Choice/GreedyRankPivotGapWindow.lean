module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapBlocks
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapPartition
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # A long gap contains a full block of one sorted list -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList

open Finset WeakBatch
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {b m : ℕ}
  {r : Equiv.Perm V} {P G : Finset V}

omit [Fintype V] [LinearOrder V] in
/-- At least one list has 2m members of a gap of length at least 2bm. -/
theorem long_row (f : V → Fin b) (hb : 0 < b) (large : 2*b*m ≤ G.card) :
    ∃ j : Fin b, 2*m ≤ (G.filter fun x => f x = j).card := by
  by_contra! short
  have fewer : (∑ j : Fin b, (G.filter fun x => f x = j).card) < ∑ _ : Fin b, 2*m :=
    sum_lt_sum_of_nonempty ⟨⟨0, hb⟩, mem_univ _⟩ fun j _ => short j
  have count : G.card = ∑ j : Fin b, (G.filter fun x => f x = j).card :=
    card_eq_sum_card_fiberwise (f := f) fun _ _ => mem_univ _
  rw [← count, sum_const, smul_eq_mul, card_univ, Fintype.card_fin,
    ← Nat.mul_assoc, Nat.mul_comm b 2] at fewer
  exact large.not_gt fewer

/-- In any interval containing at least 2m names from one list, the
aligned block starting just after its leftmost partial block fits
entirely. The possible short tail at the end of the list is never used. -/
theorem part_in_gap {f : V → Fin b} {j : Fin b} (hg : G ∈ pivotGaps r P)
    (hm : 0 < m) (long : 2*m ≤ (G.filter fun x => f x = j).card) :
    ∃ t : ℕ, (t+1)*m ≤ (row f j).card ∧
      part f (code rankComparisonBit (tests f) r) m j t ⊆ G := by
  let S := G.filter fun x => f x = j
  let pos := position f (code rankComparisonBit (tests f) r)
  have sub : S ⊆ row f j := fun _ h => mem_row.mpr (mem_filter.mp h).2
  change 2*m ≤ S.card at long
  have live : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, left⟩ := S.exists_min_image pos live
  obtain ⟨z, hz, right⟩ := S.exists_max_image pos live
  have span : S.card ≤ pos z + 1 - pos a := by
    rw [← Nat.card_Ico]
    exact card_le_card_of_injOn pos
      (fun x hx => mem_Ico.mpr ⟨left x hx, Nat.lt_succ_of_le (right x hx)⟩)
      ((position_injOn f r j).mono (show (S : Set V) ⊆ row f j from sub))
  let t := pos a / m + 1
  have lo : pos a < t*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hi : (t+1)*m ≤ pos z + 1 := by
    have h := Nat.div_mul_le_self (pos a) m
    unfold t
    rw [Nat.succ_mul, Nat.succ_mul]
    omega
  refine ⟨t, hi.trans (Nat.succ_le_of_lt (position_lt_card r (sub hz))), ?_⟩
  intro x hx
  obtain ⟨hxj, hxpos⟩ := mem_filter.mp hx
  change pos x / m = t at hxpos
  have lower : t*m ≤ pos x := (Nat.le_div_iff_mul_le hm).mp hxpos.ge
  have upper : pos x < (t+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  exact pivotGap_between hg (mem_filter.mp ha).1 (mem_filter.mp hz).1
    ((position_le_iff r (sub ha) hxj).mp (lo.le.trans lower))
    ((position_le_iff r hxj (sub hz)).mp
      (show pos x ≤ pos z from Nat.le_of_lt_succ (upper.trans_le hi)))

/-- A single unhit aligned block witnesses any gap of length at least
2bm in any ranking consistent with the observed comparison word. -/
theorem unhit_in_gap (f : V → Fin b) (hg : G ∈ pivotGaps r P)
    (hb : 0 < b) (hm : 0 < m) (large : 2*b*m ≤ G.card) :
    ∃ A ∈ (aligned f (code rankComparisonBit (tests f) r) m).filter
        (fun A => Disjoint A P), A.Nonempty ∧ A ⊆ G := by
  obtain ⟨j, long⟩ := long_row f hb large
  obtain ⟨t, fit, sub⟩ := part_in_gap hg hm long
  have size := part_card r hm fit
  exact ⟨_, mem_filter.mpr ⟨part_mem_aligned hm size,
    Finset.disjoint_of_subset_left sub (pivotGap_disjoint hg)⟩,
    card_pos.mp (hm.trans_eq size.symm), sub⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList
