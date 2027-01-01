module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapLists
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Aligned full blocks of names -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList

open Finset WeakBatch
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {b m : ℕ}

/-- The part of one row with within-row positions in block number t. -/
noncomputable def part (f : V → Fin b) (w : ↥(tests f) → Bool) (m : ℕ)
    (j : Fin b) (t : ℕ) : Finset V :=
  (row f j).filter fun y => position f w y / m = t

/-- Keep only full blocks of m names. No assumption on the reported word
is needed for the cardinality or disjointness properties. -/
noncomputable def aligned (f : V → Fin b) (w : ↥(tests f) → Bool) (m : ℕ) :
    Finset (Finset V) :=
  (univ.image fun x => part f w m (f x) (position f w x / m)).filter fun A => A.card = m

variable {f : V → Fin b} {w : ↥(tests f) → Bool} {j : Fin b} {t : ℕ} {A : Finset V}

theorem aligned_card (h : A ∈ aligned f w m) : A.card = m :=
  (mem_filter.mp h).2

theorem part_mem_aligned (hm : 0 < m) (size : (part f w m j t).card = m) :
    part f w m j t ∈ aligned f w m := by
  obtain ⟨x, hx⟩ := card_pos.mp (size.symm ▸ hm : 0 < (part f w m j t).card)
  obtain ⟨hxj, hxt⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, ?_⟩, size⟩
  rw [mem_row.mp hxj, hxt]

theorem aligned_pairwise (f : V → Fin b) (w : ↥(tests f) → Bool) (m : ℕ) :
    (aligned f w m : Set (Finset V)).PairwiseDisjoint id := by
  intro A ha B hb ne
  obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
  refine disjoint_left.mpr ?_
  intro z hx hy
  obtain ⟨hxj, hxt⟩ := mem_filter.mp hx
  obtain ⟨hyj, hyt⟩ := mem_filter.mp hy
  apply ne
  rw [(mem_row.mp hxj).symm.trans (mem_row.mp hyj), hxt.symm.trans hyt]

/-- On a realized word, whenever the right endpoint lies within the row,
the aligned part has exactly m names. -/
theorem part_card (r : Equiv.Perm V) (hm : 0 < m) (hi : (t+1)*m ≤ (row f j).card) :
    (part f (code rankComparisonBit (tests f) r) m j t).card = m := by
  let w := code rankComparisonBit (tests f) r
  have window (a : ℕ) : a / m = t ↔ a ∈ Ico (t*m) ((t+1)*m) := by
    rw [mem_Ico, ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
    omega
  have covered : (part f w m j t).image (position f w) = Ico (t*m) ((t+1)*m) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact (window _).mp (mem_filter.mp hx).2
    · intro ha
      have ha' := (mem_Ico.mp ha).2.trans_le hi
      have pos : a ∈ (row f j).image (position f w) := by
        rw [show (row f j).image (position f w) = range (row f j).card from position_image f r j]
        exact mem_range.mpr ha'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp pos
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, (window _).mpr ha⟩, rfl⟩
  have inj : Set.InjOn (position f w) (part f w m j t) :=
    (position_injOn f r j).mono fun _ h => (mem_filter.mp h).1
  have eq := congrArg Finset.card covered
  rw [card_image_of_injOn inj, Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left] at eq
  exact eq

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList
