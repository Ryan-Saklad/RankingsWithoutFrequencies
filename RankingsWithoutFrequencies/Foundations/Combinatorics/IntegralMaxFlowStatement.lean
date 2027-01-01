module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Integral flow optimization on finite directed multigraphs. -/

namespace RankingsWithoutFrequencies.Foundations.Combinatorics

open Finset

/-- The integral maximum flow theorem of Ford and Fulkerson.
Capacities are natural numbers and the competitor may have real-valued flows.
The objective is net flow out of the source. Loops and parallel edges are allowed. -/
def IntegralMaxFlowNet : Prop :=
  ∀ {E X : Type*} [Fintype E] [Fintype X] [DecidableEq X]
    (src dst : E → X) (cap : E → ℕ) (s t : X), s ≠ t →
    ∃ f : E → ℕ, (∀ e, f e ≤ cap e) ∧
      (∀ v, v ≠ s → v ≠ t → (∑ e with src e = v, f e) = ∑ e with dst e = v, f e) ∧
      ∀ g : E → ℝ, (∀ e, 0 ≤ g e) → (∀ e, g e ≤ cap e) →
        (∀ v, v ≠ s → v ≠ t → (∑ e with src e = v, g e) = ∑ e with dst e = v, g e) →
        (∑ e with src e = s, g e) - (∑ e with dst e = s, g e) ≤
          (↑(∑ e with src e = s, f e) : ℝ) - ↑(∑ e with dst e = s, f e)

/-- When all edges into the source have zero capacity the objective reduces
to the sum of the outgoing flows. No assumption on edges out of the sink is needed. -/
def IntegralMaxFlow : Prop :=
  ∀ {E X : Type*} [Fintype E] [Fintype X] [DecidableEq X]
    (src dst : E → X) (cap : E → ℕ) (s t : X), s ≠ t →
    (∀ e, dst e = s → cap e = 0) →
    ∃ f : E → ℕ, (∀ e, f e ≤ cap e) ∧
      (∀ v, v ≠ s → v ≠ t → (∑ e with src e = v, f e) = ∑ e with dst e = v, f e) ∧
      ∀ g : E → ℝ, (∀ e, 0 ≤ g e) → (∀ e, g e ≤ cap e) →
        (∀ v, v ≠ s → v ≠ t → (∑ e with src e = v, g e) = ∑ e with dst e = v, g e) →
        (∑ e with src e = s, g e) ≤ ↑(∑ e with src e = s, f e)

end RankingsWithoutFrequencies.Foundations.Combinatorics
