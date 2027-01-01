module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement

@[expose] public section

/-! # A quadratic-size obstruction to approximate recovery -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- For every width t ≥ 2, on n ≥ t²+2t names some two supports of
equal size k ≤ 5t²/2 exchange at least k/5 rankings. At this size every
deterministic strategy, even one allowed to return an inconsistent
estimate, incurs worst-case loss at least ⌊t²/2⌋. -/
def GreedyRankWeakPlane (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, 2 ≤ t → t*t+2*t ≤ Fintype.card V →
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ 5*t*t ∧ k ≤ 5*(t*t/2) ∧
      (∃ A B : Finset (Equiv.Perm V), A.card = k ∧ B.card = k ∧
        SameRankPatterns t A B ∧ (A \ B).card = t*t/2 ∧ (B \ A).card = t*t/2) ∧
      ∀ q d : ℕ, Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q →
        t*t/2 ≤ d

end RankingsWithoutFrequencies.Foundations.Choice
