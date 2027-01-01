module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapsStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchPack
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

@[expose] public section

/-! # Positions in the lists sorted by a common comparison word -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList

open Finset WeakBatch
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {b k : ℕ}

/-- The names assigned to one of the b lists. -/
def row (f : V → Fin b) (j : Fin b) : Finset V :=
  univ.filter fun x => f x = j

omit [LinearOrder V] in
@[simp] theorem mem_row {f : V → Fin b} {j : Fin b} {x : V} :
    x ∈ row f j ↔ f x = j := by simp [row]

/-- All within-list comparisons, including harmless diagonal comparisons. -/
def tests (f : V → Fin b) : Finset (V × V) :=
  univ.biUnion fun x => ({x} : Finset V) ×ˢ row f (f x)

@[simp] theorem mem_tests {f : V → Fin b} {x y : V} :
    (x,y) ∈ tests f ↔ f y = f x := by simp [tests]

/-- A capacity bound suffices for a common list assignment with at most
nk comparisons. Each name belongs to exactly one list. -/
theorem exists_lists (size : Fintype.card V ≤ b * k) :
    ∃ f : V → Fin b, (∀ j, (row f j).card ≤ k) ∧ (tests f).card ≤ Fintype.card V * k := by
  obtain ⟨D, small, cover⟩ := WeakBatch.blocks (univ : Finset V) (by
    simpa only [card_univ] using size : (univ : Finset V).card ≤ b * k)
  choose f hf using fun x => cover x (mem_univ x)
  have bound (j : Fin b) : (row f j).card ≤ k := by
    refine (card_le_card ?_).trans (small j).2
    intro x hx
    exact mem_row.mp hx ▸ hf x
  refine ⟨f, bound, ?_⟩
  rw [← card_univ]
  exact card_biUnion_le_card_mul _ _ _ fun x _ => by
    simpa only [card_product, card_singleton, one_mul] using bound (f x)

/-- The zero-based position computed solely from answers within the
name's list. On a realizable word this counts strictly smaller ranks. -/
noncomputable def position (f : V → Fin b) (w : ↥(tests f) → Bool) (x : V) : ℕ :=
  ((row f (f x)).filter fun y => ∃ h : (x,y) ∈ tests f, w ⟨(x,y), h⟩ = false).card

variable {f : V → Fin b} {j : Fin b} {x y : V} {r : Equiv.Perm V}

/-- For any realization of the word the computed position is its rank
in the specified list. -/
theorem position_code (r : Equiv.Perm V) (hx : x ∈ row f j) :
    position f (code rankComparisonBit (tests f) r) x =
      ((row f j).filter fun y => r y < r x).card := by
  unfold position
  rw [mem_row.mp hx]
  apply congrArg Finset.card
  apply filter_congr
  intro y hy
  have h : (x,y) ∈ tests f := mem_tests.mpr ((mem_row.mp hy).trans (mem_row.mp hx).symm)
  simp [WeakBatch.code, rankComparisonBit, h]

theorem position_lt_card (r : Equiv.Perm V) (hx : x ∈ row f j) :
    position f (code rankComparisonBit (tests f) r) x < (row f j).card := by
  rw [position_code r hx]
  apply card_lt_card
  exact ⟨filter_subset _ _, fun back => (lt_irrefl _ (mem_filter.mp (back hx)).2)⟩

/-- The within-list positions preserve and reflect the observed order. -/
theorem position_le_iff (r : Equiv.Perm V) (hx : x ∈ row f j) (hy : y ∈ row f j) :
    position f (code rankComparisonBit (tests f) r) x ≤
      position f (code rankComparisonBit (tests f) r) y ↔ r x ≤ r y := by
  rw [position_code r hx, position_code r hy]
  constructor
  · intro h
    apply le_of_not_gt
    intro rev
    apply h.not_gt
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans rev⟩
    · intro back
      exact lt_irrefl _ (mem_filter.mp (back (mem_filter.mpr ⟨hy, rev⟩))).2
  · intro h
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans_le h⟩

theorem position_injOn (f : V → Fin b) (r : Equiv.Perm V) (j : Fin b) :
    Set.InjOn (position f (code rankComparisonBit (tests f) r)) (row f j) := by
  intro x hx y hy e
  exact r.injective (le_antisymm ((position_le_iff r hx hy).mp e.le)
    ((position_le_iff r hy hx).mp e.ge))

/-- Sorted positions fill the entire interval starting at zero. -/
theorem position_image (f : V → Fin b) (r : Equiv.Perm V) (j : Fin b) :
    (row f j).image (position f (code rankComparisonBit (tests f) r)) =
      range (row f j).card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (position_lt_card r hx)
  · rw [card_range, card_image_of_injOn (position_injOn f r j)]

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.PivotList
