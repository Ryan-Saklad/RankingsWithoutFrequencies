module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideStatement

@[expose] public section

/-! # Query lower bounds at the uniform identification thresholds -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- Every deterministic strategy at or above its class's uniform
threshold requires at least Ψ/26 queries. The known-size class excludes
the full space and the capped class consists of nonempty populations. -/
def GreedyRankWideThresholdLower (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k : ℕ, 2 ≤ n → 1 ≤ k →
    let bound (W : Set (Finset (Equiv.Perm V))) (v : ℕ) :=
      ∀ t q : ℕ, v ≤ t →
        Solves rankComparisonBit W (fun A out => out = A) t q →
        wideLogScale n k t ≤ 26*(q : ℝ)
    (k < Nat.factorial n → bound {A | A.card = k} (knownWidth k)) ∧
      bound {A | A.Nonempty ∧ A.card ≤ k} (capWidth k)

end RankingsWithoutFrequencies.Foundations.Choice
