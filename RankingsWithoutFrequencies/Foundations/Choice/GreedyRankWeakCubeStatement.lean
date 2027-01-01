module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakUnits
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

/-! # The common support of two populations in the binary cube -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

/-- Neighbors outside M in the cube, representing words by their
sets of one coordinates and flips by symmetric difference. -/
def weakCubeBoundary {I : Type*} [DecidableEq I] [Fintype I]
    (M : Finset (Finset I)) : Finset (Finset I) :=
  ((M ×ˢ (univ : Finset I)).image fun p => p.1 ∆ {p.2}) \ M

/-- On t+1 coordinates, for a prescribed set M of private words,
its external vertex boundary is the least possible common part by inclusion. -/
def WeakPatternCube (I : Type*) [DecidableEq I] [Fintype I] : Prop :=
  ∀ t : ℕ, Fintype.card I = t+1 → ∀ M : Finset (Finset I),
    IsLeast {C | ∃ A B : Finset (Finset I), SameWeakPatterns weakSetBit t A B ∧
      A ∆ B = M ∧ A ∩ B = C} (weakCubeBoundary M)

end RankingsWithoutFrequencies.Foundations.Choice
