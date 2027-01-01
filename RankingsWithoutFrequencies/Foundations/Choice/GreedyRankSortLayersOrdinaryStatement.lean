module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersStatement

@[expose] public section

/-! # Logarithmic depth sorting for the given linear order -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

/-- Ordinary sorting using the order of the wire values. The output
must be monotone and must include every input name. -/
def OrdinaryLogDepthSort (V : Type*) [LinearOrder V] (D : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ L : List (SortLayer n), L.length ≤ D * Nat.clog 2 n ∧
    ∀ x : Fin n → V,
      Monotone (runLayers (fun z => decide (z.1 ≤ z.2)) L x) ∧
      Set.range x ⊆ Set.range (runLayers (fun z => decide (z.1 ≤ z.2)) L x)

/-- A depth bound for ordinary sorting transfers to hidden ranks
using the same network at each size. -/
def OrdinarySortTransfer (V : Type*) [LinearOrder V] : Prop :=
  ∀ {D : ℕ}, OrdinaryLogDepthSort V D → LogDepthSort V D

/-- Parallel sorting in the comparison-query model from the ordinary
network bound, with an explicit constant independent of the name set. -/
def ParallelSortFromOrdinary (V : Type*) [LinearOrder V] : Prop :=
  ∀ {D : ℕ}, OrdinaryLogDepthSort V D → ParallelSort V (1 + 8 * (D : ℝ))

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
