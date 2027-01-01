module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFlowStatement
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! # Perturbations of greedy path extraction -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

namespace RankPivot

variable {P I : Type*} (edges : P → {T : Finset I // T.Nonempty}) (good : Set P)

/-- Full bottleneck of a path at the current integral capacities. -/
noncomputable def width (c : I → ℕ) (r : P) : ℕ :=
  (edges r).val.inf' (edges r).property c

/-- Subtract the full width from every used edge. -/
noncomputable def rest (c : I → ℕ) (r : P) (i : I) : ℕ :=
  if i ∈ (edges r).val then c i - width edges c r else c i

/-- Successful width in a prescribed order, skipping paths of zero width.
Paths can be repeated and the list need not exhaust the input. -/
noncomputable def score (c : I → ℕ) : List P → ℕ
  | [] => 0
  | r :: s => (if r ∈ good then width edges c r else 0) + score (rest edges c r) s

/-- Maximum successful width over all finite orders. -/
noncomputable def best (c : I → ℕ) : ℕ :=
  sSup (Set.range (score edges good c))

/-- Number of edges with positive capacity. -/
noncomputable def supportSize [Fintype I] (c : I → ℕ) : ℕ :=
  (univ.filter fun i => 0 < c i).card

end RankPivot

open RankPivot

/-- An integral perturbation by at most ε per edge changes the score of
a list of length n by at most (Fibonacci(n+2) − 1)ε. For the maximum,
the one-sided bound uses the positive support size of the first input. -/
def GreedyRankPivotStability (P I : Type*) [Fintype I] : Prop :=
  ∀ (edges : P → {T : Finset I // T.Nonempty}) (good : Set P) (c h : I → ℕ) (ε : ℕ),
    (∀ i, c i ≤ h i + ε) → (∀ i, h i ≤ c i + ε) →
    (∀ s, score edges good c s + ε ≤
      score edges good h s + Nat.fib (s.length + 2) * ε) ∧
    best edges good c + ε ≤ best edges good h + Nat.fib (supportSize c + 2) * ε

end RankingsWithoutFrequencies.Foundations.Choice
