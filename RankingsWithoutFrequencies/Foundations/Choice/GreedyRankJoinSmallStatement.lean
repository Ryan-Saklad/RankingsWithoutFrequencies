module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinAdaptiveStatement
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log

/-! # Single-coordinate support extension and the uniform comparison budget -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

/-- The width range allowing exact recovery at known size k. -/
def Admissible (t k : ℕ) : Prop :=
  0 < t ∧ k ≤ 2*t ∧ (k < 2*t ∨ 3 ≤ t)

/-- The uniform weak-comparison width at known positive population size. -/
def knownWidth (k : ℕ) : ℕ := if k ≤ 4 then k/2+1 else (k+1)/2

/-- The uniform weak-comparison width at a positive upper bound on size. -/
def capWidth (k : ℕ) : ℕ := if k ≤ 2 then k else k-1

/-- Append a single bit to arbitrary old profiles, starting only with
an upper list of at most k possibilities. -/
def AppendBit (w : X → I → Bool) : Prop :=
  ∀ (t k : ℕ) (L : Finset I) (prior : Finset (↥L → Bool)) (i : I),
    Admissible t k → prior.card ≤ k →
    Solves w {A | A.card ≤ k ∧ profiles w L A ⊆ prior}
      (fun A => Covers (profiles w (insert i L) A) (tolerance t k)) t (k+1)

/-- Uniform query bound, taking the cheaper of a fixed complete list
and within-block comparisons followed by merge levels. -/
def uniformBound (n t : ℕ) : ℕ :=
  14000 + 1048576 * min (n*n ⌈/⌉ t) (n * (1 + Nat.clog 2 (n ⌈/⌉ t)))

end WeakJoin

open WeakJoin

/-- The one-bit extension theorem for any family of binary tests. -/
def WeakJoinAppendBit (X I : Type*) : Prop := ∀ w : X → I → Bool, AppendBit w

/-- Simulate an individual decision tree with a shared initial list at
any admissible width, for a known size or a cap of at most t+1. -/
def WeakJoinSequential (X I : Type*) : Prop :=
  ∀ (w : X → I → Bool) (t k d : ℕ) (L : Finset I)
    (T : (↥L → Bool) → Sequence.QueryTree I Bool X), Admissible t k →
    (∀ x, (T (code w L x)).run (w x) = x ∧ (T (code w L x)).depth (w x) ≤ d) →
    Solves w {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (1 + (k+1)*(L.card+k*d))

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- Uniform bound at every admissible width, including the finite
small-width cases. Costs count whole weak queries. -/
def GreedyRankJoinUniform : Prop :=
  ∀ t k : ℕ, Admissible t k →
    Solves (rankComparisonBit (V := V)) {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (uniformBound (Fintype.card V) t)

/-- The two width choices for known size and unknown size under a cap,
each with the same numerical query bound in terms of the chosen width. -/
def GreedyRankJoinWidths : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Solves (rankComparisonBit (V := V)) {A | A.card = k}
      (fun A out => out = A) (knownWidth k) (uniformBound (Fintype.card V) (knownWidth k)) ∧
    Solves (rankComparisonBit (V := V)) {A | A.card ≤ k}
      (fun A out => out = A) (capWidth k) (uniformBound (Fintype.card V) (capWidth k))

end RankingsWithoutFrequencies.Foundations.Choice
