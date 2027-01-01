module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapStatement

@[expose] public section

/-! # Exact overlap at small widths and just before disjointness -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open scoped symmDiff

/-- The least possible cardinality of the common part is c, given t
comparisons per query and exactly m rankings private to one population
or the other. The populations may have unequal sizes. -/
def IsLeastRankOverlap (V : Type*) [Fintype V] [LinearOrder V] (t m c : ℕ) : Prop :=
  IsLeast {r : ℕ | ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
    (A ∆ B).card = m ∧ (A ∩ B).card = r} c

/-- When there is one fewer private ranking than the joint size of
a smallest disjoint collision, exactly one common ranking is necessary
and sufficient. -/
def GreedyRankWeakOverlapTail (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, t+2 ≤ Fintype.card V → IsLeastRankOverlap V t (2^(t+1)-1) 1

/-- Exact remaining overlap values at width two and the overlap at
width three with six private rankings even on just five names. -/
def GreedyRankWeakSmallOverlap (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  (4 ≤ Fintype.card V → IsLeastRankOverlap V 2 5 3 ∧ IsLeastRankOverlap V 2 6 2) ∧
    (5 ≤ Fintype.card V → IsLeastRankOverlap V 3 6 7)

end RankingsWithoutFrequencies.Foundations.Choice
