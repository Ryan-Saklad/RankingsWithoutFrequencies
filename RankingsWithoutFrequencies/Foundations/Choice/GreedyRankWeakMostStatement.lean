module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimaxStatement
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

/-! # The query cost of attaining the minimum worst-case loss -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- Every finite separating list for binary tests yields an estimator with
loss at most the quadratic radius. Resolving each object by a width-t
query permits exact output at the same cost. -/
def WeakPatternMost (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool) (L : Finset I) (t k d : ℕ), Function.Injective (code w L) →
    2 ≤ t → 1 ≤ k → 4*k ≤ t*t →
    (weakPatternRadius t k ≤ d ∨ ∀ x, ∃ S : Finset I, S.card ≤ t ∧
      ∀ y, (∀ i ∈ S, w y i = w x i) → y = x) →
    Solves w {A | A.card = k}
      (fun A (E : Finset X) => E.card = k ∧ (A \ E).card ≤ d)
      t (3*k*(L.card ⌈/⌉ (t ⌈/⌉ 8)))

/-- For known size k up to one quarter of the squared width, every
worst-case loss attainable by any finite adaptive strategy is attainable
within 12 k ceil(n²/t) frequency-free queries. The least loss is zero on
at most t+1 names and the quadratic radius otherwise. -/
def GreedyRankWeakMost (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ t k d : ℕ, 2 ≤ t → 1 ≤ k → 4*k ≤ t*t →
    let w := rankComparisonBit (V := V)
    let G := fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d
    let W := {A : Finset (Equiv.Perm V) | A.card = k}
    ((∃ q, Solves w W G t q) ↔ (if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d) ∧
    ((if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d →
      Solves w W G t (12*k*((n*n) ⌈/⌉ t)))

/-- Batches of at most ceil(t/8) binary tests use at most 2k queries each,
including the final membership decisions, to achieve the quadratic loss
radius or exact recovery when every object has a width-t certificate. -/
def WeakPatternMostTwo (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool) (L : Finset I) (t k d : ℕ), Function.Injective (code w L) →
    2 ≤ t → 1 ≤ k → 4*k ≤ t*t →
    (weakPatternRadius t k ≤ d ∨ ∀ x, ∃ S : Finset I, S.card ≤ t ∧
      ∀ y, (∀ i ∈ S, w y i = w x i) → y = x) →
    Solves w {A | A.card = k}
      (fun A (E : Finset X) => E.card = k ∧ (A \ E).card ≤ d)
      t (2*k*(L.card ⌈/⌉ (t ⌈/⌉ 8)))

/-- For known size k up to t²/4, at most 8k ceil(n²/t) queries of width t
attain the minimum worst-case loss among all finite adaptive strategies.
It is zero on at most t+1 names and the quadratic radius otherwise. -/
def GreedyRankWeakMostEight (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ t k d : ℕ, 2 ≤ t → 1 ≤ k → 4*k ≤ t*t →
    let w := rankComparisonBit (V := V)
    let G := fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d
    let W := {A : Finset (Equiv.Perm V) | A.card = k}
    ((∃ q, Solves w W G t q) ↔ (if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d) ∧
    ((if n ≤ t+1 then 0 else weakPatternRadius t k) ≤ d →
      Solves w W G t (8*k*((n*n) ⌈/⌉ t)))

end RankingsWithoutFrequencies.Foundations.Choice
