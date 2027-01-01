module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotGapsStatement

@[expose] public section

/-! # Reduction from pivot gaps to missed blocks of observed words -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

/-- For every positive number b of lists of capacity k, a fixed comparison
set of size at most nk determines block families for each possible answer
word. The blocks at scale i are disjoint and have length m = 2^i b². For
any pivot set, an upper bound N on the number of missed blocks times m³
at each scale gives a bound of 32N on the squared large gaps in every
realization of that word. -/
def GreedyRankPivotGapReduction (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ k b : ℕ, 0 < b → Fintype.card V ≤ b*k →
    ∃ L : Finset (V × V), L.card ≤ Fintype.card V * k ∧
      ∃ B : (↥L → Bool) → ℕ → Finset (Finset V),
        (∀ w i, (B w i : Set (Finset V)).PairwiseDisjoint id) ∧
        (∀ w i, ∀ A ∈ B w i, A.card = 2^i*b^2) ∧
        ∀ (r : Equiv.Perm V) (P : Finset V) (N : ℕ),
          (∀ i : ℕ, ((B (code rankComparisonBit L r) i).filter
            (fun A => Disjoint A P)).card * (2^i*b^2)^3 ≤ N) →
          (∑ G ∈ pivotGaps r P with 2*b^3 ≤ G.card, G.card^2) ≤ 32*N

/-- For at most n reported words from the initial common comparisons,
a single set of at most 3k/2 pivots bounds the sum of squared large gaps
by 32n in every ranking consistent with any reported word. -/
def GreedyRankPivotGapWords (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ k b : ℕ, 40 ≤ b → Fintype.card V ≤ b*k →
    ∃ L : Finset (V × V), L.card ≤ Fintype.card V * k ∧
      ∀ W : Finset (↥L → Bool), W.card ≤ Fintype.card V →
        ∃ P : Finset V, 2 * P.card ≤ 3 * k ∧
          ∀ r : Equiv.Perm V, code rankComparisonBit L r ∈ W →
            (∑ G ∈ pivotGaps r P with 2*b^3 ≤ G.card, G.card^2) ≤ 32 * Fintype.card V

end RankingsWithoutFrequencies.Foundations.Choice
