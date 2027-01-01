module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersStatement
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

/-! # Scheduling comparison layers in parallel rounds -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open RankingsWithoutFrequencies.Foundations.Sequence

/-- Number of consecutive layers in one round, with a single layer at small widths. -/
def sortRoundSpan (y : ℕ) : ℕ := max 1 (Nat.log 4 y)

/-- At width `n * y`, a network of arbitrary depth admits one round per
block of `sortRoundSpan y` layers, including the last partial block. The
query size bound holds along every answer path. Against the parallel
oracle for any fixed comparison function the tree computes the exact
network output, even with repeated input names. -/
def SortLayerRounds (V : Type*) : Prop :=
  ∀ {n y : ℕ}, 1 ≤ y → ∀ (L : List (SortLayer n)) (x : Fin n → V),
    ∃ T : QueryTree (Finset (V × V)) (V × V → Bool) (Fin n → V),
      (∀ o, T.depth o = L.length ⌈/⌉ sortRoundSpan y ∧
        ∀ S ∈ T.queries o, S.card ≤ n * y) ∧
      ∀ f, T.run (parallelBits f) = runLayers f L x

/-- Networks of depth at most `D * ⌈log₂ n⌉` admit an adaptive simulation
at every positive width multiplier, with uniform constant `1 + 8 * D`. -/
def LogDepthLayerRounds (V : Type*) : Prop :=
  ∀ (D n y : ℕ), 2 ≤ n → 1 ≤ y →
    ∀ L : List (SortLayer n), L.length ≤ D * Nat.clog 2 n →
    ∀ x : Fin n → V,
      ∃ T : QueryTree (Finset (V × V)) (V × V → Bool) (Fin n → V),
        ∀ f : V × V → Bool,
          let o := parallelBits f
          (T.depth o : ℝ) ≤ (1 + 8 * (D : ℝ)) *
            (1 + Real.logb 2 n / Real.logb 2 (1 + (y : ℝ))) ∧
          (∀ S ∈ T.queries o, S.card ≤ n * y) ∧ T.run o = runLayers f L x

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
