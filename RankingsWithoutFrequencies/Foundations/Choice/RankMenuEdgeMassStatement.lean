module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuCore
public import RankingsWithoutFrequencies.Foundations.Probability.Coupling
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The tokens ranked weakly below `i` in the strict order `r`. -/
def rankLowerSet (r : Equiv.Perm V) (i : V) : Finset V :=
  Finset.univ.filter fun j => r j ≤ r i

/-- The mass of orders that select `i` from the fixed menu `S`. -/
noncomputable def rankMenuMass (p : Equiv.Perm V → ℝ) (S : RankMenu V) (i : V) : ℝ :=
  eventMass p {r | rankMenuChoice r S = i}

/-- The Boolean-lattice edge from `A` to `A.erase i` has the mass of orders
whose remaining set at deletion of `i` is `A`. -/
noncomputable def rankEdgeMass (p : Equiv.Perm V → ℝ) (i : V) (A : Finset V) : ℝ :=
  eventMass p {r | rankLowerSet r i = A}

/-- Total mass leaving a Boolean-lattice vertex towards smaller sets. -/
noncomputable def rankVertexMass (p : Equiv.Perm V → ℝ) (A : Finset V) : ℝ :=
  ∑ i, rankEdgeMass p i A

/-- Complete separate menu probabilities and Boolean-lattice edge masses carry
exactly the same information about a signed order law. -/
def RankMenuEdgeMassIdentification (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ p q : Equiv.Perm V → ℝ,
    (∀ i A, rankEdgeMass p i A = rankEdgeMass q i A) ↔
      (∀ S i, rankMenuMass p S i = rankMenuMass q S i)

end RankingsWithoutFrequencies.Foundations.Choice
