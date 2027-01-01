module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideMergeStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCostLowerStatement

@[expose] public section

/-! # Explicit constants for optimal recovery through population width -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- All admissible populations admit an exact strategy of cost at most
3G times the per-round coefficient and hence at most 5739G. -/
def GreedyRankWideRoundCost (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ t k : ℕ, 1 ≤ n → 1 ≤ k → Admissible t k →
    ∃ q : ℕ, Solves rankComparisonBit (rankPopulations V t k) (fun A out => out = A) t q ∧
      (q : ℝ) ≤ 3 * roundCost t k * recoveryLogScale n k ∧
      (q : ℝ) ≤ 5739 * recoveryLogScale n k

/-- For all widths at least the corresponding uniform threshold, a
deterministic strategy uses at most 5739G weak queries. The lower
constant 1/20 applies at all widths at most k. Both conventions require
a nonempty population. Known sizes below n! give the nontrivial cases. -/
def GreedyRankWideCost (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  (∀ k t : ℕ, 2 ≤ n → 1 ≤ k →
    let upper (W : Set (Finset (Equiv.Perm V))) (v : ℕ) :=
      v ≤ t → ∃ q : ℕ, Solves rankComparisonBit W (fun A out => out = A) t q ∧
        (q : ℝ) ≤ 5739 * recoveryLogScale n k
    upper {A | A.card = k} (knownWidth k) ∧
    upper {A | A.Nonempty ∧ A.card ≤ k} (capWidth k)) ∧
    GreedyRankCostLower V

end RankingsWithoutFrequencies.Foundations.Choice
