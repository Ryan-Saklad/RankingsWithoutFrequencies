module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinAdaptiveStatement
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log

/-! # Recovering populations of strict rankings by shared lists and merges

The single-order construction uses the list and merge idea of Valiant,
*Parallelism in Comparison Problems* (1975), Corollary 8. Here a single
list of comparisons serves every individual order, and the following
comparisons may differ between orders. Cost counts whole weak queries.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakJoin

variable {V : Type*}

/-- Use the cheaper of taking all unordered pairs and taking a shared
prefix followed by individual merges. Here n is the number of names
and t is the number of comparisons allowed in one weak query. -/
def sortBound (n t : ℕ) : ℕ :=
  min (14000 * max 1 (n.choose 2 ⌈/⌉ t))
    (14000 * max 1 n + 28000 * (n * Nat.clog 2 (n ⌈/⌉ t)))

end WeakJoin

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- If d levels can merge lists of size at most t into a single order,
a shared prefix of at most nt tests leaves an individual decision tree
of depth at most nd on the realized comparison profile of each ranking. -/
def GreedyRankJoinSorter : Prop :=
  ∀ t d : ℕ, Fintype.card V ≤ t * 2^d →
    ∃ L : Finset (V × V), L.card ≤ Fintype.card V * t ∧
      ∃ T : (↥L → Bool) → QueryTree (V × V) Bool (Equiv.Perm V),
        ∀ r : Equiv.Perm V,
          let U := T (code rankComparisonBit L r)
          U.run (rankComparisonBit r) = r ∧ U.depth (rankComparisonBit r) ≤ Fintype.card V * d

/-- A single weak-comparison strategy recovers every admissible population
under the explicit two-regime query bound, with k either a known size
up to 2t or an upper bound up to t+1. -/
def GreedyRankJoinSort : Prop :=
  ∀ t k : ℕ, 512 ≤ t → k ≤ 2*t →
    Solves (rankComparisonBit (V := V)) {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (WeakJoin.sortBound (Fintype.card V) t)

end RankingsWithoutFrequencies.Foundations.Choice
