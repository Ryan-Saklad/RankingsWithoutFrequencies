module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakBoundaryStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! # Deterministic minimax loss under exact support queries -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- The greatest natural r with 2r ≤ t+1 and 2r(t-r+1)+1 ≤ k.
This is zero if k is zero. -/
noncomputable def weakPatternRadius (t k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (WeakPatternLossCandidate t k) (t+1)

/-- Among strategies reporting k rankings, a worst-case loss at most d
is attainable exactly when d is at least the quadratic radius. Queries
are adaptive, deterministic, frequency-free and of width at most t.
No bound on the number of queries is imposed. -/
def GreedyRankWeakMinimax (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t k d : ℕ, t+2 ≤ Fintype.card V → WeakPatternErrorRange t k →
    ((∃ q, Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q) ↔ weakPatternRadius t k ≤ d)

/-- At size 4t−3 with t ≥ 4 there are two replacements, and at t = 3
size eight permits two disjoint populations. -/
def GreedyRankWeakCutoff (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, 3 ≤ t → t+2 ≤ Fintype.card V →
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧ A.card = B.card ∧
      (if t = 3 then A.card = 8 ∧ Disjoint A B else
        A.card + 3 = 4*t ∧ (A \ B).card = 2)

/-- At width three and size eight the quadratic radius is one. On at least
five names two indistinguishable populations force every estimate of size
eight to miss at least four rankings on one of them. This holds for every
deterministic strategy regardless of its finite query budget. -/
def GreedyRankWeakEightLoss (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  weakPatternRadius 3 8 = 1 ∧ (5 ≤ Fintype.card V →
    (∃ A B : Finset (Equiv.Perm V), SameRankPatterns 3 A B ∧
      A.card = 8 ∧ B.card = 8 ∧ Disjoint A B ∧
      ∀ E : Finset (Equiv.Perm V), E.card = 8 → 4 ≤ (A \ E).card ∨ 4 ≤ (B \ E).card) ∧
    ∀ q d : ℕ, Solves (rankComparisonBit (V := V)) {A | A.card = 8}
      (fun A (E : Finset (Equiv.Perm V)) => E.card = 8 ∧ (A \ E).card ≤ d) 3 q → 4 ≤ d)

end RankingsWithoutFrequencies.Foundations.Choice
