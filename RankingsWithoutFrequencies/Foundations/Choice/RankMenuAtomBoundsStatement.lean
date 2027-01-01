module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMassStatement

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The nonnegative excess along the prescribed rank path. Summing outgoing
vertex masses includes the full-set source once. The leading one cancels its
unit mass in a probability law. -/
noncomputable def rankAtomLowerBound (p : Equiv.Perm V → ℝ) (σ : Equiv.Perm V) : ℝ :=
  max 0 (1 + (∑ i, rankEdgeMass p i (rankLowerSet σ i)) -
    ∑ i, rankVertexMass p (rankLowerSet σ i))

/-- The smallest edge mass on the prescribed rank path. -/
noncomputable def rankAtomUpperBound [Nonempty V] (p : Equiv.Perm V → ℝ)
    (σ : Equiv.Perm V) : ℝ := by
  classical
  exact (Finset.univ.image (fun i => rankEdgeMass p i (rankLowerSet σ i))).min'
    (Finset.univ_nonempty.image _)

/-- If a signed table matches the separate winner distributions of a
probability law, its recovered edge and vertex masses bound the probability
of every designated strict order. -/
def RankMenuAtomBounds (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] : Prop :=
  ∀ p q : Equiv.Perm V → ℝ, IsProbVec q →
    (∀ S i, rankMenuMass p S i = rankMenuMass q S i) →
    ∀ σ, rankAtomLowerBound p σ ≤ q σ ∧ q σ ≤ rankAtomUpperBound p σ

end RankingsWithoutFrequencies.Foundations.Choice
