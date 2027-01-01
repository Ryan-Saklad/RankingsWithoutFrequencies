module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMassStatement
public import RankingsWithoutFrequencies.Foundations.Probability.Uniform

@[expose] public section

/-! # Exact finite seeds for separate rank menu reports -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

/-- A positive uniform seed size can reproduce every separate menu probability exactly if
and only if each probability is an integer multiple of the reciprocal seed size. -/
def UniformRankMenuSeedCriterion (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (p : Equiv.Perm V → ℝ), IsProbVec p → ∀ (K : ℕ), 0 < K →
    ((∃ rankings : Fin K → Equiv.Perm V, ∀ S i,
      rankMenuMass (pushMass rankings (uniformVec (Fin K))) S i = rankMenuMass p S i) ↔
    (∀ S i, ∃ m : ℕ, (K : ℝ) * rankMenuMass p S i = m))

end RankingsWithoutFrequencies.Foundations.Choice
