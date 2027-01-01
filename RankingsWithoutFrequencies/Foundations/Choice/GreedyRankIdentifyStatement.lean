module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionStatement
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

/-! # Identifying extreme laws by joint observations -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankingsWithoutFrequencies.Foundations.Probability

/-- An extreme fit to event probabilities is identified by the joint probabilities of
two reported events and one separating event. The whole space is allowed in each slot.
There is no support or extremality hypothesis on the competing law. -/
def FiniteEventIdentification (Ω : Type*) [Fintype Ω] : Prop :=
  ∀ (E D : Set (Set Ω)), Set.univ ∈ E → Set.univ ∈ D →
    (∀ x y : Ω, x ≠ y → ∃ S ∈ D, x ∉ S ∧ y ∈ S) →
    ∀ p q : Ω → ℝ,
      p ∈ {w | IsProbVec w ∧ ∀ A ∈ E, eventMass p A = eventMass w A}.extremePoints ℝ →
      IsProbVec q →
      (∀ A ∈ E, ∀ B ∈ E, ∀ S ∈ D, eventMass p (A ∩ B ∩ S) = eventMass q (A ∩ B ∩ S)) →
      p = q

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Equality of the joint answer distributions for at most k menus on one ranking.
A set of required menu-winner pairs discards repetitions, and contradictory answers
have probability zero. -/
def SameRankReports (k : ℕ) (p q : Equiv.Perm V → ℝ) : Prop :=
  ∀ req : Finset (RankMenu V × V), req.card ≤ k →
    eventMass p (simultaneousRankWinners ↑req) = eventMass q (simultaneousRankWinners ↑req)

/-- A law extreme among fits to the joint reports through order k is identified
among all ranking laws by joint reports through order 2k+1. -/
def GreedyRankIdentify (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (k : ℕ) (p q : Equiv.Perm V → ℝ),
    p ∈ {w | IsProbVec w ∧ SameRankReports k p w}.extremePoints ℝ →
    IsProbVec q → SameRankReports (2*k+1) p q → p = q

/-- Joint reports on triples of menus suffice to identify a ranking law extreme
among the fits to its separate menu shares. -/
def GreedyRankIdentifyThird (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ p q : Equiv.Perm V → ℝ,
    p ∈ {w | IsProbVec w ∧ rankMenuMass w = rankMenuMass p}.extremePoints ℝ →
    IsProbVec q → SameRankReports 3 p q → p = q

end RankingsWithoutFrequencies.Foundations.Choice
