module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostStatement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! # Partial recovery through nearly half the squared width -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- A batch of width b works up to populations of size binom(t−b,2)+2
and costs at most k+(b+1)(t−b−2) queries. This budget attains the least
possible worst-case loss. -/
def GreedyRankWeakMostBatches (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ t b k d : ℕ, 4 ≤ t → 1 ≤ b → b ≤ t-2 → 1 ≤ k → k ≤ (t-b).choose 2 + 2 →
    let w := rankComparisonBit (V := V)
    let G := fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d
    let W := {A : Finset (Equiv.Perm V) | A.card = k}
    ((∃ q, Solves w W G t q) ↔ (if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d) ∧
    ((if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d →
      Solves w W G t ((k+(b+1)*(t-b-2)) * (n.choose 2 ⌈/⌉ b)))

/-- For 0 < ε < 1/4, ε t ≥ 2 and k up to (1/2−ε)t², the optimal loss
is attained in 2 ceil(2/ε) k ceil(n²/t) queries or fewer. -/
def GreedyRankWeakMostExtension (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ (ε : ℝ), 0 < ε → ε < 1/4 → ∀ t k d : ℕ, 2 ≤ ε*t → 1 ≤ k →
    (k : ℝ) ≤ (1/2-ε)*t*t →
    let w := rankComparisonBit (V := V)
    let G := fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d
    let W := {A : Finset (Equiv.Perm V) | A.card = k}
    ((∃ q, Solves w W G t q) ↔ (if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d) ∧
    ((if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d →
      Solves w W G t (2*⌈2/ε⌉₊*k*((n*n) ⌈/⌉ t)))

end RankingsWithoutFrequencies.Foundations.Choice
