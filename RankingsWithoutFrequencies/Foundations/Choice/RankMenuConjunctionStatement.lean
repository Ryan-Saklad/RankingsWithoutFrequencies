module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFlowStatement

@[expose] public section

/-! # Empirical endpoints for choices required simultaneously -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- All stated winners occur in a single ranking. This also allows incompatible lists. -/
def simultaneousRankWinners (req : Set (RankMenu V × V)) : Set (Equiv.Perm V) :=
  {r | ∀ S i, (S, i) ∈ req → rankMenuChoice r S = i}

/-- Both probability endpoints for a conjunction of winner statements are realized
by K equally weighted rankings matching all reports on a common 1/K grid. -/
def RankMenuConjunctionBounds (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ K : ℕ, 0 < K → RankMenuGrid p K →
    ∀ req : Set (RankMenu V × V), ∃ lo ∈ empiricalRankFits p K, ∃ hi ∈ empiricalRankFits p K,
    ∀ w : Equiv.Perm V → ℝ, IsProbVec w → rankMenuMass w = rankMenuMass p →
      eventMass lo (simultaneousRankWinners req) ≤ eventMass w (simultaneousRankWinners req) ∧
      eventMass w (simultaneousRankWinners req) ≤ eventMass hi (simultaneousRankWinners req)

end RankingsWithoutFrequencies.Foundations.Choice
