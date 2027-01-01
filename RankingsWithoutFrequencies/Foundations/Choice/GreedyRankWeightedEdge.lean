module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCreditEdge
import Mathlib.Tactic

@[expose] public section

/-! # Capacity reservation on a grid of 128 rounded scales -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- At a cutoff u of at least one eighth, the 128 rounded scales with the
two indicated weight caps leave room to remove u on every edge of load
between u and one, measured relative to the base scale. -/
theorem greedyRankWeightedEdge (u t : ℝ) (w : ℕ → ℝ)
    (hu : 1 / 8 ≤ u) (hut : u ≤ t) (ht : t < 1)
    (hw : ∀ j ∈ range 128, 0 ≤ w j ∧ w j ≤
      if j < 64 then 1 / (65 + (j : ℝ)) else 1 / (2 * (65 + (j : ℝ)))) :
    ∑ j ∈ range 128, w j * ((u * (1 + ((j : ℝ) + 1) / 64)) *
      (⌊t / (u * (1 + ((j : ℝ) + 1) / 64))⌋₊ : ℝ)) ≤ t - u := by
  have h := greedyRankCreditEdge 64 (by decide) u t w hu hut ht
  norm_num at h hw ⊢
  exact h hw

end RankingsWithoutFrequencies.Foundations.Choice
