module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Parallel comparisons on one restriction of an order -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakJoin

/-- The individual oracle returns just the bits queried in this round.
All other coordinates are filled with a fixed dummy value. -/
noncomputable def parallelBits {I : Type*} (f : I → Bool) (S : Finset I) (i : I) : Bool :=
  if i ∈ S then f i else false

/-- Parallel comparison sorting in the model of Valiant, as in Alon,
Azar and Vishkin, FOCS 1986, Section 2.3. With |U|y comparisons per round,
the individual oracle determines the order restricted to U within
C(1+log₂|U|/log₂(1+y)) rounds. Costs are required on every actual input. -/
def ParallelSort (V : Type*) [LinearOrder V] (C : ℝ) : Prop :=
  ∀ (U : Finset V) (y : ℕ), 2 ≤ U.card → 1 ≤ y →
    ∃ T : QueryTree (Finset (V × V)) (V × V → Bool) (V × V → Bool),
      ∀ r : Equiv.Perm V,
        let o := parallelBits (rankComparisonBit r)
        (T.depth o : ℝ) ≤ C * (1 + Real.logb 2 U.card / Real.logb 2 (1 + (y : ℝ))) ∧
        (∀ S ∈ T.queries o, S.card ≤ U.card * y) ∧
        ∀ p ∈ U ×ˢ U, T.run o p = rankComparisonBit r p

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
