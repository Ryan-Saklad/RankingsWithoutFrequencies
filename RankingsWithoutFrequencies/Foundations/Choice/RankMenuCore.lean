module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Menus and top-ranked choice on a finite linear order

Core definitions of nonempty menus (`RankMenu`) and the top-ranked winner
(`rankMenuChoice`) of a strict ranking permutation, without query-tree or
adaptive-probe dependencies.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- A mask is a nonempty set of retained alternatives. -/
abbrev RankMenu (V : Type*) := {S : Finset V // S.Nonempty}

variable {V : Type*} [LinearOrder V]

/-- The highest-ranked alternative on a fixed menu. The permutation maps
alternatives to distinct ranks in the fixed label order. -/
def rankMenuChoice (r : Equiv.Perm V) (S : RankMenu V) : V :=
  r.symm ((S.1.image r).max' (S.2.image r))

/-- The chosen alternative belongs to its menu. -/
theorem rankMenuChoice_mem (r : Equiv.Perm V) (S : RankMenu V) :
    rankMenuChoice r S ∈ S.1 := by
  let m := (S.1.image r).max' (S.2.image r)
  have member : m ∈ S.1.image r := max'_mem _ _
  obtain ⟨i, hi, value⟩ := mem_image.mp member
  simpa [rankMenuChoice, m, ← value] using hi

/-- The chosen alternative ranks at least as high as every alternative in the menu. -/
theorem rankMenuChoice_le (r : Equiv.Perm V) (S : RankMenu V) {j : V} (hj : j ∈ S.1) :
    r j ≤ r (rankMenuChoice r S) := by
  change r j ≤ r (r.symm ((S.1.image r).max' (S.2.image r)))
  rw [Equiv.apply_symm_apply]
  exact le_max' _ _ (mem_image_of_mem _ hj)

/-- Distinct ranks make the menu winner unique. -/
theorem rankMenuChoice_eq_of_mem_max (r : Equiv.Perm V) (S : RankMenu V) {a : V}
    (ha : a ∈ S.1) (hmax : ∀ j ∈ S.1, r j ≤ r a) : rankMenuChoice r S = a :=
  r.injective (le_antisymm (hmax _ (rankMenuChoice_mem r S)) (rankMenuChoice_le r S ha))

end RankingsWithoutFrequencies.Foundations.Choice
