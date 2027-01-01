module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideStatement

@[expose] public section

/-! # Lower bound for all sufficiently wide weak ranking queries -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- At every width t ≥ k/2, deterministic exact recovery requires
at least Ψ/50 queries, where Ψ is the wide logarithmic scale.
This holds for known size k below the size of the full space and for
every upper bound k on the size of a nonempty support. -/
def GreedyRankWideLower (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k t q : ℕ, 2 ≤ n → 1 ≤ k → k ≤ 2*t →
    ((k < Nat.factorial n ∧ Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A E => E = A) t q) ∨
     Solves (rankComparisonBit (V := V)) {A | A.Nonempty ∧ A.card ≤ k}
        (fun A E => E = A) t q) →
      wideLogScale n k t ≤ 50*(q : ℝ)

end RankingsWithoutFrequencies.Foundations.Choice
