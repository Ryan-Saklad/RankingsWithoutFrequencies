module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Factorial.Basic

/-! # A counting bound for adaptive weak comparison queries

A query reports the set of joint answers on a batch, with no multiplicities.
The bounds count queries, with no computational restriction on decoding.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

/-- A grid of p intercepts and b rows in a field of size p fits in n names.
Choose s distinct slopes and use k−s fixed rankings outside the union of
the variable families. No extra names are required to mark the slopes. -/
def RankSlopeRoom (n p b s k : ℕ) : Prop :=
  IsPrimePow p ∧ 2 ≤ b ∧ b ≤ p ∧ s ≤ p ∧ s ≤ k ∧ p*b ≤ n ∧
    (s = k ∨ s * (Nat.factorial b)^p + (k-s) ≤ Nat.factorial n)

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- One hard family works at every query width and depth. Each deterministic
adaptive tree can recover at most 2^(qt) populations in this family when
each realized path takes at most q batches of at most t comparisons. -/
def GreedyRankSlopeFamily : Prop :=
  ∀ p b s k, RankSlopeRoom (Fintype.card V) p b s k →
    ∃ H : Finset (Finset (Equiv.Perm V)),
      H.card = (Nat.factorial b)^(p*s) ∧ (∀ A ∈ H, A.card = k) ∧
      ∀ (t q : ℕ) (T : QueryTree (Finset (V × V)) (Set (V × V → Bool))
          (Finset (Equiv.Perm V))),
        (∀ A ∈ H, T.depth (reply rankComparisonBit A) ≤ q ∧
          ∀ S ∈ T.queries (reply rankComparisonBit A), S.card ≤ t) →
        (H.filter fun A => T.run (reply rankComparisonBit A) = A).card ≤ 2^(q*t)

/-- Recovering all populations of size exactly k requires enough binary
answers to encode every order in the independent blocks of the slope family.
The same bound holds for any larger class of admissible populations. -/
def GreedyRankSlope : Prop :=
  ∀ p b s k t q, RankSlopeRoom (Fintype.card V) p b s k →
    ∀ W : Set (Finset (Equiv.Perm V)), (∀ A, A.card = k → A ∈ W) →
      Solves (rankComparisonBit (V := V)) W (fun A out => out = A) t q →
        (Nat.factorial b)^(p*s) ≤ 2^(q*t)

end RankingsWithoutFrequencies.Foundations.Choice
