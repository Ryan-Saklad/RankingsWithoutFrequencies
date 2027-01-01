module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallStatement
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Identification by comparisons on a finite set of names

The width depends both on the number of rankings and on the number of
names. The oracle of Mao and Wu, *Learning Mixtures of Permutations*,
Definition 2.2, supplies the sets of answers without frequencies.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakJoin

/-- Any separating family of fewer than n binary tests embeds into rankings
on n names. For every width the embedding preserves and reflects equality
of the sets of joint answers. -/
def GreedyRankFiniteWidthEncoding (V X I : Type*) [Fintype V] [LinearOrder V] [Fintype I] :
    Prop :=
  ∀ w : X → I → Bool, Function.Injective w → Fintype.card I < Fintype.card V →
    ∃ E : X ↪ Equiv.Perm V, ∀ (t : ℕ) (A B : Finset X),
      SameRankPatterns t (A.map E) (B.map E) ↔ SameWeakPatterns w t A B

/-- Each ranking has a query of width at most n−1, with different names
in each comparison, whose answers isolate it among all rankings. -/
def GreedyRankConsecutive (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ r : Equiv.Perm V, ∃ S : Finset (V × V),
    S.card ≤ Fintype.card V - 1 ∧ (∀ p ∈ S, p.1 ≠ p.2) ∧
    ∀ q : Equiv.Perm V, (∀ p ∈ S, rankComparisonBit q p = rankComparisonBit r p) → q = r

/-- On n ≥ t+2 names, a collision at width t can consist of swapping
just one ranking in any population size from 2t+1 through n!−1. There
are also disjoint collisions at size 2^t, and nested ones of sizes t+1
and t+2. All three assertions include width zero. -/
def GreedyRankFiniteWidthExamples (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t : ℕ, t+2 ≤ Fintype.card V →
    (∀ k, 2*t+1 ≤ k → k < Nat.factorial (Fintype.card V) →
      ∃ A B : Finset (Equiv.Perm V),
        A.card = k ∧ B.card = k ∧ (A ∩ B).card + 1 = k ∧ A ≠ B ∧ SameRankPatterns t A B) ∧
    (∃ A B : Finset (Equiv.Perm V),
        A.card = 2^t ∧ B.card = 2^t ∧ Disjoint A B ∧ A ≠ B ∧ SameRankPatterns t A B) ∧
    (∃ A B : Finset (Equiv.Perm V),
        A.card = t+1 ∧ B.card = t+2 ∧ A ⊂ B ∧ SameRankPatterns t A B)

/-- Exact comparison widths for known positive support size k below n!,
and for nonempty supports of size at most k. The uniform thresholds are
truncated at n−1 in both cases. -/
def GreedyRankFiniteWidth (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  let n := Fintype.card V
  ∀ k t : ℕ, 2 ≤ n → 1 ≤ k →
    (k < Nat.factorial n →
      ((∀ A B : Finset (Equiv.Perm V), A.card = k → B.card = k →
        SameRankPatterns t A B → A = B) ↔ min (knownWidth k) (n-1) ≤ t)) ∧
    ((∀ A B : Finset (Equiv.Perm V), A.Nonempty → B.Nonempty → A.card ≤ k → B.card ≤ k →
        SameRankPatterns t A B → A = B) ↔ min (capWidth k) (n-1) ≤ t)

end RankingsWithoutFrequencies.Foundations.Choice
