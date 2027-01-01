module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyParityMoments
public import RankingsWithoutFrequencies.Foundations.Probability.TotalVariationTests

@[expose] public section

/-! # One-sided equality at the support threshold for joint reports

Joint reports on a separating family of binary tests include intersections
of at most t positive answers. They determine all mixed yes/no cells of
the same order. A competing law has no support restriction.
-/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

namespace RankBoundary

variable {X J : Type*} {T : X → J → Bool} {t : ℕ}

/-- A conjunction of positive answers. -/
def joint (T : X → J → Bool) (s : Finset J) : Set X :=
  {x | ∀ j ∈ s, T x j = true}

/-- A signed law invisible to all reports of the given order. -/
def Invisible [Fintype X] (T : X → J → Bool) (t : ℕ) (g : X → ℝ) : Prop :=
  ∀ s : Finset J, s.card ≤ t → eventMass g (joint T s) = 0

/-- Test agreement with a reference law. -/
def Same [Fintype X] (T : X → J → Bool) (t : ℕ) (p q : X → ℝ) : Prop :=
  ∀ s : Finset J, s.card ≤ t → eventMass p (joint T s) = eventMass q (joint T s)

/-- A binary test is constant, a selected bit, or its complement. -/
def Simple {I : Type*} (f : (I → Bool) → Bool) : Prop :=
  (∃ b, ∀ z, f z = b) ∨ ∃ i : I, (∀ z, f z = z i) ∨ (∀ z, f z = !z i)

/-- A full Boolean cube of feasible points. Its axes are actual tests
and every other test is constant or reads one axis with either polarity. -/
structure Cube (T : X → J → Bool) (t : ℕ) where
  axes : Finset J
  size : axes.card = t+1
  vertex : (axes → Bool) → X
  recover : ∀ z (i : axes), T (vertex z) i = z i
  reads : ∀ j, Simple (fun z => T (vertex z) j)
  phase : Bool

namespace Cube

/-- Ordinary product parity, oriented toward the occupied half. -/
def sign (C : Cube T t) (z : C.axes → Bool) : ℝ :=
  boolSign C.phase * RankPairParity.signs univ z

/-- Signed unit mass on the two parity halves and zero elsewhere. -/
def direction (C : Cube T t) : X → ℝ := pushMass C.vertex C.sign

/-- Transfer the same amount from every occupied vertex to every
opposite vertex. -/
def transfer (C : Cube T t) (p : X → ℝ) (c : ℝ) : X → ℝ := p - c • C.direction

/-- The full classification of the fitting laws. The reference occupies
precisely the positive parity half, and the allowed transfer runs from
zero to its smallest positive mass. -/
def Classifies [Fintype X] (C : Cube T t) (p : X → ℝ) (fits : (X → ℝ) → Prop) : Prop :=
  (∀ x, 0 < p x ↔ C.direction x = 1) ∧
  (∀ q, fits q ↔ ∃ c : ℝ, 0 ≤ c ∧ (∀ x, 0 < p x → c ≤ p x) ∧ q = C.transfer p c) ∧
  (∀ a b, totalVariation (C.transfer p a) (C.transfer p b) = 2^t * |a-b|)

end Cube

/-- The binary indicator that the specified alternative wins its menu. -/
def winner {V : Type*} [LinearOrder V] (r : Equiv.Perm V) (e : RankMenu V × V) : Bool :=
  decide (rankMenuChoice r e.1 = e.2)

end RankBoundary

open RankBoundary

/-- The equality case of the one-sided signed support bound.
No assumption is made on the number or size of negative entries. -/
def GreedyRankBoundarySigned {X J : Type*} [Fintype X] (T : X → J → Bool) (t : ℕ) : Prop :=
  ∀ g : X → ℝ, Invisible T t g → g ≠ 0 → (univ.filter fun x => 0 < g x).card ≤ 2^t →
    ∃ (C : Cube T t) (c : ℝ), 0 < c ∧ g = c • C.direction

/-- One-sided support classification for an arbitrary separating
family of binary tests, including all competing probability laws. -/
def GreedyRankBoundary {X J : Type*} [Fintype X] (T : X → J → Bool) (t : ℕ) : Prop :=
  ∀ p q : X → ℝ, IsProbVec p → IsProbVec q → Same T t p q → p ≠ q →
    (univ.filter fun x => 0 < p x).card ≤ 2^t →
    ∃ C : Cube T t, C.Classifies p (fun r => IsProbVec r ∧ Same T t p r)

/-- The same cube and segment classification for actual joint winner
reports, including every menu-winner indicator on the completed cube. -/
def GreedyRankBoundaryRanking (V : Type*) [Fintype V] [LinearOrder V] (t : ℕ) : Prop :=
  ∀ p q : Equiv.Perm V → ℝ, IsProbVec p → IsProbVec q → SameRankReports t p q → p ≠ q →
    (univ.filter fun x => 0 < p x).card ≤ 2^t →
    ∃ C : Cube (winner (V := V)) t, C.Classifies p (fun r => IsProbVec r ∧ SameRankReports t p r)

end RankingsWithoutFrequencies.Foundations.Choice

end
