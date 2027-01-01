module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthStatement
public import Mathlib.Data.Nat.Log

/-! # Exact parity exchanges and the interval below the uniform width -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- On at least `t+2` names, a collision can exchange `2^t` rankings in
each direction at every size with room for this exchange. In particular
at widths one and two even size `2t+1` can admit such a collision. -/
def GreedyRankWeakParityPadding (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, t+2 ≤ Fintype.card V →
    let exchange := fun k => ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      A.card = k ∧ B.card = k ∧ (A \ B).card = 2^t ∧ (B \ A).card = 2^t
    (∀ k, 2^t ≤ k → k+2^t ≤ Nat.factorial (Fintype.card V) → exchange k) ∧
    (1 ≤ t → t ≤ 2 → exchange (2*t+1))

/-- For four or more names, when is there a width between the consecutive
comparison cutoff and the uniform threshold, excluding the latter? -/
def WeakJoin.NarrowWidthInterval : Prop :=
  ∀ n k : ℕ, 4 ≤ n →
    ((∃ t, n-1 ≤ t ∧ t < WeakJoin.knownWidth k) ↔ 2*n-1 ≤ k) ∧
    ((∃ t, n-1 ≤ t ∧ t < WeakJoin.capWidth k) ↔ n+1 ≤ k)

/-- Exact coincidences of the weak uniform widths and the bit length of
the population size. The known-size widths agree also at size eight. -/
def WeakJoin.WidthBitLength : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (WeakJoin.knownWidth k = Nat.log 2 k+1 ↔ k ≤ 6 ∨ k = 8) ∧
    (WeakJoin.capWidth k = Nat.log 2 k+1 ↔ k ≤ 4) ∧
    (5 ≤ k → WeakJoin.knownWidth k = (k+1)/2) ∧
    (3 ≤ k → WeakJoin.capWidth k = k-1)

end RankingsWithoutFrequencies.Foundations.Choice
