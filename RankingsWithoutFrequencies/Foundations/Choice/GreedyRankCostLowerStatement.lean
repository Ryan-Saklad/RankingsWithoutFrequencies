module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostScale

@[expose] public section

/-! # Lower bounds at comparison widths up to the size parameter -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- For known size below the full ranking space and for a positive
size cap, any deterministic exact strategy at width t ≤ k has worst-case
cost at least G/20 for all n ≥ 2, and at least B/25 for these same n.
The capped class consists of nonempty populations. -/
def GreedyRankCostLower (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k t q : ℕ, 2 ≤ n → 1 ≤ k → t ≤ k →
    ((k < Nat.factorial n ∧ Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A E => E = A) t q) ∨
     Solves (rankComparisonBit (V := V)) {A | A.Nonempty ∧ A.card ≤ k}
        (fun A E => E = A) t q) →
      recoveryLogScale n k ≤ 20*(q : ℝ) ∧
      recoveryScale n k ≤ 25*q

end RankingsWithoutFrequencies.Foundations.Choice
