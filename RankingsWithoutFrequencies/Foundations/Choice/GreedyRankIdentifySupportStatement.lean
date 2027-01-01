module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyParityStatement

@[expose] public section

/-! # Support needed for ambiguity in joint winner reports -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

/-- If even signed ranking laws differ but agree through order d, each must
strictly exceed the other on at least 2^d rankings. -/
def GreedyRankIdentifySupport (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (d : ℕ) (p q : Equiv.Perm V → ℝ), SameRankReports d p q → p ≠ q →
    2^d ≤ (univ.filter fun r => p r > q r).card ∧
    2^d ≤ (univ.filter fun r => p r < q r).card

/-- A single law with fewer than 2^d positive rankings is identified by its
order-d joint winner reports among all nonnegative laws. -/
def GreedyRankIdentifySparse (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (d : ℕ) (p q : Equiv.Perm V → ℝ), SameRankReports d p q →
    (∀ r, 0 ≤ q r) → (univ.filter fun r => 0 < p r).card < 2^d → p = q

/-- At exactly 2^d rankings per law, maximally separated examples exist on d+1
binary blocks at every order d. Both are extreme even for the common data
at any lower order k with d ≤ 2k. -/
def GreedyRankIdentifySupportSharp : Prop :=
  ∀ d : ℕ, ∃ p q : RankPanel.Cube.Ballot (Fin (d+1)) → ℝ,
    IsProbVec p ∧ IsProbVec q ∧ SameRankReports d p q ∧ totalVariation p q = 1 ∧
    (univ.filter fun r => 0 < p r).card = 2^d ∧
    (univ.filter fun r => 0 < q r).card = 2^d ∧
    ∀ k : ℕ, k ≤ d → d ≤ 2*k →
      p ∈ {w | IsProbVec w ∧ SameRankReports k p w}.extremePoints ℝ ∧
      q ∈ {w | IsProbVec w ∧ SameRankReports k p w}.extremePoints ℝ

end RankingsWithoutFrequencies.Foundations.Choice
