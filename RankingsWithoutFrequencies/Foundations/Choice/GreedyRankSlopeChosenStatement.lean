module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideColumns
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeGrid
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Query counts for prescribed finite-field grids -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch RankingsWithoutFrequencies.Foundations.Sequence

variable {V F B D J : Type*} [LinearOrder V] [Field F]
    [LinearOrder F] [LinearOrder B] [LinearOrder D]

/-- The rankings in a chosen slope class. The input labelling is arbitrary.
The output order lists the intercept blocks and then the spare names. -/
def RankSlope.chosen (u : B ↪ F) (e : ((F ×ₗ B) ⊕ₗ D) ≃o V)
    (labels : Equiv.Perm V) (slope : J ↪ F) (j : J) (p : F → Equiv.Perm B) :
    Equiv.Perm V :=
  labels.trans (RankSlope.board u e (slope j) p)

/-- For any placement of the grid, any choice of rows and distinct slopes
and any fixed extra rankings outside those classes, the family of all
independent choices has size (b!)^(ps). A tree using at most q queries of
width t on the family correctly recovers at most 2^(qt) members. -/
def GreedyRankSlopeChosen (V F B D J : Type*) [Fintype V] [LinearOrder V]
    [Field F] [Fintype F] [LinearOrder F] [Fintype B] [LinearOrder B]
    [LinearOrder D] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (u : B ↪ F) (e : ((F ×ₗ B) ⊕ₗ D) ≃o V) (labels : Equiv.Perm V) (slope : J ↪ F),
    2 ≤ Fintype.card B →
    let r := RankSlope.chosen u e labels slope
    ∀ Z : Finset (Equiv.Perm V), (∀ j p, r j p ∉ Z) →
      let H := univ.image (choicePopulation r Z)
      H.card = (Nat.factorial (Fintype.card B))^(Fintype.card F * Fintype.card J) ∧
      (∀ A ∈ H, A.card = Fintype.card J + Z.card) ∧
      ∀ (t q : ℕ) (T : QueryTree (Finset (V × V)) (Set (V × V → Bool))
          (Finset (Equiv.Perm V))),
        (∀ A ∈ H, T.depth (reply rankComparisonBit A) ≤ q ∧
          ∀ S ∈ T.queries (reply rankComparisonBit A), S.card ≤ t) →
        (H.filter fun A => T.run (reply rankComparisonBit A) = A).card ≤ 2^(q*t)

end RankingsWithoutFrequencies.Foundations.Choice
