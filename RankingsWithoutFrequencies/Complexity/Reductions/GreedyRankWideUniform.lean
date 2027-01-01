module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideBounds
public import RankingsWithoutFrequencies.Complexity.Reductions.GreedyRankParallelSort
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Uniform deterministic query complexity at all sufficient widths

The sorting step uses the Seiferas network bound in the AKS
formalization and the comparison-round simulation of its layers.
-/

namespace RankingsWithoutFrequencies.Complexity.Reductions

open RankingsWithoutFrequencies.Foundations.Choice RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

universe u

/-- The least successful query budget lies between two absolute
positive multiples of Ψ. The constants are independent of the number
of names, size parameter, width, and choice of size convention. -/
theorem greedyRankWideUniform : GreedyRankWideUniform.{u} := by
  obtain ⟨C,hc,sort⟩ := greedyRankParallelSort.{u}
  exact ⟨C,hc,fun V _ _ => greedyRankWide hc (sort V)⟩

/-- Specializing the coefficient to the checked depth of Seiferas's
networks gives an entirely numerical version of the same bound. -/
theorem greedyRankWideExplicit (V : Type*) [Fintype V] [LinearOrder V] :
    GreedyRankWide V (1 + 8 * (↑(141 * 10^62 : ℕ) : ℝ)) :=
  greedyRankWide (by positivity)
    (SortSchedule.ordinaryLogDepthSort_of_networks (Sorting.logarithmic_networks V)).parallelSort

end RankingsWithoutFrequencies.Complexity.Reductions
