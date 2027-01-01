module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimaxStatement
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-! # Loss beyond the quadratic radius -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- From size `first` through `n! - r` the quadratic radius is `r - 1`.
A pair with identical replies exchanges exactly `r` rankings in each direction,
and every deterministic strategy can miss at least `r` rankings, even when
allowed to return an inconsistent estimate. The interval is nonempty. -/
def WeakRankLossInterval (V : Type*) [Fintype V] [LinearOrder V] (t first r : ℕ) : Prop :=
  first + r ≤ Nat.factorial (Fintype.card V) ∧
    ∀ k : ℕ, first ≤ k → k + r ≤ Nat.factorial (Fintype.card V) →
      weakPatternRadius t k + 1 = r ∧
      (∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧ A.card = k ∧ B.card = k ∧
        (A \ B).card = r ∧ (B \ A).card = r) ∧
      ∀ q d : ℕ, Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q →
        r ≤ d

/-- At even width at least four, the first size after the exact error
range already forces loss at least `t / 2 + 1` on at least `t + 3` names. -/
def GreedyRankWeakEvenLoss (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, 4 ≤ t → Even t → t + 3 ≤ Fintype.card V →
    let first := t ^ 2 / 2 + t + 2
    (∀ k, WeakPatternErrorRange t k ↔ 1 ≤ k ∧ k < first) ∧
      WeakRankLossInterval V t first (t / 2 + 1)

/-- At odd width at least five on at least `t + 4` names, two sizes after
the extended range ending at `K`, loss is at least `(t + 3) / 2`. -/
def GreedyRankWeakOddLoss (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, 5 ≤ t → Odd t → t + 4 ≤ Fintype.card V →
    let K := (t + 1) ^ 2 / 2 + ((t - 1) ⌈/⌉ 3)
    WeakRankLossInterval V t (K + 2) ((t + 3) / 2)

end RankingsWithoutFrequencies.Foundations.Choice
