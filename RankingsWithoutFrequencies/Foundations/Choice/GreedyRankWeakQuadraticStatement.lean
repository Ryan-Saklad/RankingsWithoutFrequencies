module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakManyStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostStatement
public import Mathlib.Analysis.Real.Sqrt

/-! # Quadratic overlap and the width for vanishing relative loss -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch
open scoped symmDiff

/-- Throughout the range from more than `t` to `t²` private words, the
minimum common part of two indistinguishable populations has order `t²`.
The upper bound is attainable with any prescribed split of the private words. -/
def GreedyRankWeakQuadratic (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t m : ℕ, 2 ≤ t → t < m → m ≤ t*t → t*t + 2*t ≤ Fintype.card V →
    (∃ c : ℕ, IsLeast {j | ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A ∆ B).card = m ∧ (A ∩ B).card = j} c ∧ t*t ≤ 16*c ∧ c < 2*t*t) ∧
    ∀ a b : ℕ, a+b = m → ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A \ B).card = a ∧ (B \ A).card = b ∧ (A ∩ B).card < 2*t*t

/-- At width `⌈2√k⌉` the exact minimax loss is less than `√k/2`, with the
stated query budget. At width through `⌊√(2k/5)⌋`, at least a tenth of the
population can be missed even without a query budget when `k ≥ 160` and
the number of names is at least `k/2`. -/
def GreedyRankWeakWidthScale (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let t := ⌈2 * Real.sqrt k⌉₊
    let n := Fintype.card V
    let fits := fun v q d => Solves (rankComparisonBit (V := V)) {A | A.card = k}
      (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) v q
    (∃ d : ℕ, IsLeast {j | ∃ q, fits t q j} d ∧ (d : ℝ) < Real.sqrt k / 2 ∧
      fits t (12*k*((n*n) ⌈/⌉ t)) d) ∧
    (160 ≤ k → k ≤ 2*n → ∀ v q d, 5*v*v ≤ 2*k → fits v q d → k ≤ 10*d)

/-- At width `⌈2√k⌉`, a budget of `8k ceil(n²/t)` queries attains the
minimum loss, strictly below `√k/2`. For `k ≥ 160` and `2n ≥ k`, every width
through `⌊√(2k/5)⌋` forces loss at least `k/10` even with unrestricted budget. -/
def GreedyRankWeakWidthScaleEight (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let t := ⌈2 * Real.sqrt k⌉₊
    let n := Fintype.card V
    let fits := fun v q d => Solves (rankComparisonBit (V := V)) {A | A.card = k}
      (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) v q
    (∃ d : ℕ, IsLeast {j | ∃ q, fits t q j} d ∧ (d : ℝ) < Real.sqrt k / 2 ∧
      fits t (8*k*((n*n) ⌈/⌉ t)) d) ∧
    (160 ≤ k → k ≤ 2*n → ∀ v q d, 5*v*v ≤ 2*k → fits v q d → k ≤ 10*d)

end RankingsWithoutFrequencies.Foundations.Choice
