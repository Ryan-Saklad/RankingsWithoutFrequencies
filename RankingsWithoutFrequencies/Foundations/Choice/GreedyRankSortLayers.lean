module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersDecode
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayersOrdinary
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortRounds

@[expose] public section

/-! # Parallel sorting from a logarithmic-depth sorting network

The comparison bound of Alon, Azar and Vishkin, FOCS 1986, Section 2.3,
follows by evaluating blocks of a sorting network and decoding all
comparisons from the ordered output. The constant depends only on the
depth coefficient and is uniform over the input sets and widths.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

universe u

variable {V : Type*} [LinearOrder V] {D : ℕ}

/-- On a set of size `n ≥ 2`, width `n * y` suffices for sorting in at
most `(1 + 8D) (1 + log₂ n / log₂ (1 + y))` rounds at every `y ≥ 1`. -/
theorem parallelSort_of_logDepthSort_explicit (h : LogDepthSort V D) :
    ParallelSort V (1 + 8 * (D : ℝ)) := by
  intro U y hu hy
  obtain ⟨L, hd, hs⟩ := h U.card hu
  obtain ⟨x, hx⟩ := exists_sort_input U
  obtain ⟨T, ht⟩ := parallelEval_of_logDepth_explicit V D U.card y hu hy L hd x
  refine ⟨T.map sortedComparison, ?_⟩
  intro r
  obtain ⟨depth, cost, run⟩ := ht (rankComparisonBit r)
  obtain ⟨hmon, hr⟩ := hs r x
  rw [← run] at hmon hr
  rw [hx] at hr
  obtain ⟨hdepth, hqueries, hout⟩ := sortedComparison_tree U r T hmon hr
  exact ⟨hdepth.symm ▸ depth, hqueries.symm ▸ cost, hout⟩

/-- The same positive constant works at every size and width. -/
theorem parallelSort_of_logDepthSort (h : LogDepthSort V D) :
    ∃ C : ℝ, 0 < C ∧ ParallelSort V C :=
  ⟨1 + 8 * (D : ℝ), by positivity, parallelSort_of_logDepthSort_explicit h⟩

/-- A network sorting the ordinary order suffices to recover the
restriction of any hidden ranking by parallel comparisons. -/
theorem OrdinaryLogDepthSort.parallelSort (h : OrdinaryLogDepthSort V D) :
    ParallelSort V (1 + 8 * (D : ℝ)) :=
  parallelSort_of_logDepthSort_explicit h.logDepthSort

/-- A common bound on network depth gives one positive comparison-round
constant for every ordered type, including infinite types. -/
theorem parallelSort_uniform_of_ordinary
    (h : ∀ W : Type u, [LinearOrder W] → OrdinaryLogDepthSort W D) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Type u, [LinearOrder W] → ParallelSort W C :=
  ⟨1 + 8 * (D : ℝ), by positivity, fun W _ => (h W).parallelSort⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
