module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMassStatement

@[expose] public section

/-! # Integral flows of strict rankings -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A ranking uses the edge adding `i` whose upper endpoint is its lower set at `i`. -/
def rankPathEdge (r : Equiv.Perm V) (i : V) (A : Finset V) : ℕ :=
  if rankLowerSet r i = A then 1 else 0

/-- The total ascending edge weight from `A` to its immediate supersets. -/
def rankFlowOutgoing (f : V → Finset V → ℕ) (A : Finset V) : ℕ :=
  ∑ i ∈ univ.filter (· ∉ A), f i (insert i A)

/-- Nonnegative integer edge weights of a Boolean-lattice flow of value `K`.
The edge indexed by `(i,A)` goes from `A.erase i` to `A`, so `i` must belong to `A`. -/
structure IntegralRankFlow (f : V → Finset V → ℕ) (K : ℕ) : Prop where
  zero_of_notMem : ∀ i A, i ∉ A → f i A = 0
  balance : ∀ A, (∑ i, f i A) + (if A = ∅ then K else 0) =
    rankFlowOutgoing f A + (if A = univ then K else 0)

/-- Every integral rank flow of value `K` is the sum of `K` full paths,
with repetitions allowed. -/
def IntegralRankFlowDecomposition (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (f : V → Finset V → ℕ) (K : ℕ), IntegralRankFlow f K →
    ∃ ranks : Fin K → Equiv.Perm V, ∀ i A, (∑ k, rankPathEdge (ranks k) i A) = f i A

end RankingsWithoutFrequencies.Foundations.Choice
