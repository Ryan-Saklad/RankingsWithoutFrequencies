module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRoundStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideStatement

@[expose] public section

/-! # Explicit merge and all-pairs costs for a population of rankings -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

namespace WeakJoin

/-- In the admissible range, accept a nonempty population up to size
k when k ≤ t+1, and require size exactly k when k > t+1. -/
def rankPopulations (V : Type*) (t k : ℕ) : Set (Finset (Equiv.Perm V)) :=
  {A | A.Nonempty ∧ A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}

/-- Query cost per extension round, taking the cheaper of one-bit
increments and the absolute bound for a whole batch. -/
def roundCost (t k : ℕ) : ℕ := min 1913 ((k+1)*t)

/-- The smaller of the all-pairs round count and the round count for
merging sorted blocks of up to t names. -/
def mergeRounds (n t : ℕ) : ℕ :=
  min (n.choose 2 ⌈/⌉ t) ((n ⌈/⌉ 2) + 2 * (n-1) * Nat.clog 2 (n ⌈/⌉ t))

end WeakJoin

open WeakJoin

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- For bottom blocks of size at most a, the common initial list
needs at most n(a−1)/2 comparisons. After reading the list, individual
merges use at most n−1 comparisons per level. -/
def GreedyRankWideMerge : Prop :=
  let n := Fintype.card V
  ∀ a d : ℕ, n ≤ a*2^d →
    ∃ L : Finset (V × V), 2 * L.card ≤ n*(a-1) ∧
      ∃ T : (↥L → Bool) → QueryTree (V × V) Bool (Equiv.Perm V),
        ∀ r : Equiv.Perm V,
          let U := T (code rankComparisonBit L r)
          U.run (rankComparisonBit r) = r ∧ U.depth (rankComparisonBit r) ≤ (n-1)*d

/-- Every admissible population is recoverable within the exact
all-pairs versus grouped-merge round budget. -/
def GreedyRankWideBeta : Prop :=
  ∀ t k : ℕ, Admissible t k →
    Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t
      (roundCost t k * mergeRounds (Fintype.card V) t)

end RankingsWithoutFrequencies.Foundations.Choice
