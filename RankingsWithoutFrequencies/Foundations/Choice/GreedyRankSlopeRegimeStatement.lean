module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallStatement

/-! # Finite query lower bounds at the two recovery widths -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

/-- A dyadic field and an integer number of rows realize the sparse or
padded regime. The grid uses at least two thirds of the available names. -/
def GreedyRankSlopeParameters : Prop :=
  ∀ n k s : ℕ, 32 ≤ n → 1 ≤ s → 8*s ≤ n → s ≤ k → k ≤ n*n →
    ∃ p b : ℕ, RankSlopeRoom n p b s k ∧ 2*n ≤ 3*(p*b) ∧
      Nat.clog 2 (1+n/s) ≤ 8*Nat.log 2 b

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- At any query width t, recovering populations of known size k up to n²
requires qt at least sn·⌈log₂(1+⌊n/s⌋)⌉/24, simultaneously for every
positive s ≤ min(k,⌊n/8⌋). -/
def GreedyRankSlopeRegime : Prop :=
  let n := Fintype.card V
  ∀ k s t q : ℕ, 32 ≤ n → 1 ≤ s → 8*s ≤ n → s ≤ k → k ≤ n*n →
    Solves (rankComparisonBit (V := V)) {A | A.card = k} (fun A out => out = A) t q →
      s*n*Nat.clog 2 (1+n/s) ≤ 24*(q*t)

/-- At the uniform width for known size or for a size cap, respectively,
the worst-case query count scales at least as n·⌈log₂(1+⌊n/k⌋)⌉/24 up to
k = n/8, and at least as max(1,n²/(60k)) beyond. A known full population
is excluded. Size caps can exceed the number of rankings. -/
def GreedyRankSlopeWidths : Prop :=
  let n := Fintype.card V
  ∀ k q : ℕ, 32 ≤ n → 1 ≤ k →
    ((k < Nat.factorial n ∧ Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A out => out = A) (knownWidth k) q) ∨
     Solves (rankComparisonBit (V := V)) {A | A.card ≤ k}
        (fun A out => out = A) (capWidth k) q) →
      1 ≤ q ∧ (8*k ≤ n → n*Nat.clog 2 (1+n/k) ≤ 24*q) ∧
        (n < 8*k → n*n ≤ 60*(q*k))

end RankingsWithoutFrequencies.Foundations.Choice
