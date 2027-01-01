module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankAnchor
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionPath
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbeStatement
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! # Representing a marked acyclic network by disjoint binary comparisons

Each arc owns two alternatives. On the ascending path of a ranking,
use of that arc reverses their order. A mark requests the order
corresponding to nonuse. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset LinearFlowCut RankPrefix
open scoped Classical

namespace RankFlag

/-- Two alternatives for each arc, with a fixed order on their labels. -/
abbrev Label (I : Type*) := I ×ₗ Bool

variable {I : Type*} [LinearOrder I]

/-- The alternative added at the start of the arc. -/
def start (e : I) : Label I := toLex (e,true)

/-- The alternative added at the end of the arc. -/
def finish (e : I) : Label I := toLex (e,false)

/-- Each marked arc supplies its own comparison. The start beats the
finish exactly when the arc is skipped. -/
def requests (bad : Finset I) : Set (RankMenu (Label I) × Label I) :=
  {r | ∃ e ∈ bad, r = (rankPairMenu (start e) (finish e),start e)}

end RankFlag

open RankFlag

/-- A representation by ranking edges. Every used edge copies a single
arc, every arc can be read back, and all integral subflows project.
The comparison test works simultaneously for every choice of marks. -/
structure RankFlagLift {I X : Type*} [Fintype I] [LinearOrder I] [LinearOrder X]
    (src dst : I → X) (s t : X) where
  lift : (I → ℕ) → Label I → Finset (Label I) → ℕ
  key : I → Label I × Finset (Label I)
  read : ∀ f e, lift f (key e).1 (key e).2 = f e
  copies : ∀ i A, (∀ f, lift f i A = 0) ∨ ∃ e, ∀ f, lift f i A = f e
  flow : ∀ f n, IntegralRankFlow (lift f) n ↔ Conserved src dst s t f n
  project : ∀ g n c, IntegralRankFlow g n → g ≤ lift c →
    ∃ f, Conserved src dst s t f n ∧ f ≤ c ∧ g = lift f
  clean : ∀ f bad, (∀ e ∈ bad, f e = 0) ↔
    ∀ i A, 0 < lift f i A → permitted (requests bad) i A

/-- Every finite network in topological order with source first,
sink last and at least one exit at each nonsink vertex admits the
two-alternative representation. Parallel arcs are allowed. -/
def GreedyRankNetworkLift (I X : Type*) [Fintype I] [LinearOrder I] [LinearOrder X] : Prop :=
  ∀ (src dst : I → X) (s t : X), (∀ e, src e < dst e) →
    (∀ x, s ≤ x ∧ x ≤ t) → (∀ x, x ≠ t → ∃ e, src e = x) →
    Nonempty (RankFlagLift src dst s t)

end RankingsWithoutFrequencies.Foundations.Choice
