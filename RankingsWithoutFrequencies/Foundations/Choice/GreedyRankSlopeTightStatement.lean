module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeRegimeStatement

@[expose] public section

/-! # Explicit query lower bounds from large slope grids -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- At least four rows, at least four fifths of all points on the grid,
and a fourth-power bound on the rounded logarithmic factor. -/
def GreedyRankSlopeTightParameters : Prop :=
  ∀ n k s : ℕ, 32 ≤ n → 1 ≤ s → 8*s ≤ n → s ≤ k → k ≤ n*n →
    ∃ p b : ℕ, RankSlopeRoom n p b s k ∧ 4 ≤ b ∧ 4*n ≤ 5*(p*b) ∧
      2^Nat.clog 2 (1+n/s) ≤ b^4

/-- An exact deterministic strategy for any class containing every
size-k population spends qt ≥ snΛ/10 and qt ≥ 4sn/5. -/
def GreedyRankSlopeTight (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k s t q : ℕ, 32 ≤ n → 1 ≤ s → 8*s ≤ n → s ≤ k → k ≤ n*n →
    ∀ W : Set (Finset (Equiv.Perm V)), (∀ A, A.card = k → A ∈ W) →
      Solves rankComparisonBit W (fun A out => out = A) t q →
        s*n*Nat.clog 2 (1+n/s) ≤ 10*(q*t) ∧ 4*s*n ≤ 5*(q*t)

end RankingsWithoutFrequencies.Foundations.Choice
