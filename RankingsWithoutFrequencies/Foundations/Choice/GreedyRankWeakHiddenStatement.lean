module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartialStatement

@[expose] public section

/-! # Attainment of the common-part bounds for rankings -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- On n ≥ t+2 names the common-part bound is attained for every division
of at most t+1 private rankings, and also at t+2 with t+1 on one side.
At equal sizes this gives equality in the quadratic replacement bound
for every positive r with 2r ≤ t+1. -/
def GreedyRankWeakHidden (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, t+2 ≤ Fintype.card V →
    (∀ a b : ℕ, 0 < a+b → (a+b ≤ t+1 ∨ (a = t+1 ∧ b = 1)) →
      ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
        (A \ B).card = a ∧ (B \ A).card = b ∧
        2 * (A ∩ B).card + (a+b)*(a+b+1) = 2*((a+b)*(t+1)+1)) ∧
    (∀ r : ℕ, 0 < r → 2*r ≤ t+1 →
      ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
        A.card = B.card ∧ (A \ B).card = r ∧ 2*r*(t+1)+1 = A.card + 2*r*r)

end RankingsWithoutFrequencies.Foundations.Choice
