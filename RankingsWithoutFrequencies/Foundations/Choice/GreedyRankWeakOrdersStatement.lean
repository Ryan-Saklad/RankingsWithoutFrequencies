module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCostStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakQuadraticStatement

/-! # Query counts by size regime and the width for relative error -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- Uniform absolute bounds on the query count, with the sorting regime
through `k²≤n`, the diagonal, the intermediate ratio and the constant
regime made explicit. -/
def WeakJoin.QueryRegimes (n k q : ℕ) : Prop :=
  1 ≤ q ∧ recoveryLogScale n k ≤ 20*(q : ℝ) ∧ (q : ℝ) ≤ 5739*recoveryLogScale n k ∧
  (k*k ≤ n → (n : ℝ)*Real.logb 2 n ≤ 40*q ∧
    (q : ℝ) ≤ 14348*n*Real.logb 2 n) ∧
  (k = n → n+1 ≤ 20*q ∧ q ≤ 1913*n) ∧
  (n ≤ k → k ≤ n*n → n*n ≤ 20*k*q ∧ k*q ≤ 3826*n*n) ∧
  (n*n ≤ k → q ≤ 1913)

/-- For widths between the corresponding uniform threshold and the
population parameter, the optimal number of queries satisfies the
regime bounds for both known and capped sizes. -/
def GreedyRankWeakQueryRegimes (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k t : ℕ, 2 ≤ n → 1 ≤ k → t ≤ k →
    let optimum := fun (W : Set (Finset (Equiv.Perm V))) =>
      ∃ q : ℕ, IsLeast {b | Solves rankComparisonBit W (fun A out => out = A) t b} q ∧
        QueryRegimes n k q
    (k < Nat.factorial n → knownWidth k ≤ t → optimum {A | A.card = k}) ∧
    (capWidth k ≤ t → optimum {A | A.Nonempty ∧ A.card ≤ k})

/-- At any positive relative loss tolerance at most a tenth, the least
width that can guarantee a strictly smaller loss fraction is between
`√(2k/5)` and `⌈2√k⌉`, uniformly for large enough k and n at least k/2.
The quantitative threshold permits tolerances varying with k. -/
def GreedyRankWeakRelativeWidth (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 → ∀ k : ℕ,
    max 160 ⌈(1/(2*ε))^2⌉₊ ≤ k → k ≤ 2*Fintype.card V →
    ∃ w : ℕ, IsLeast {t | ∃ q d : ℕ, (d : ℝ) < ε*k ∧
        Solves (rankComparisonBit (V := V)) {A | A.card = k}
          (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q} w ∧
      2*k < 5*w*w ∧ w ≤ ⌈2*Real.sqrt k⌉₊

end RankingsWithoutFrequencies.Foundations.Choice
