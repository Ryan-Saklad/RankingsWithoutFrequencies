module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPanelRankingStatement

@[expose] public section

/-! # Ambiguity for sets of joint menu answers

The weak oracle of Mao and Wu, *Learning Mixtures of Permutations*,
Definition 2.2 and Theorem 2.7, discards multiplicities. Here the joint
answers may also be winners from arbitrary menus.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankPanel.Cube
open scoped Classical

/-- Exactly the same joint answers occur for every family of at most t menus.
Each answer vector must be realized on a single ranking. -/
def SameRankMenuPatterns {V : Type*} [LinearOrder V] (t : ℕ)
    (A B : Finset (Equiv.Perm V)) : Prop :=
  ∀ S : Finset (RankMenu V), S.card ≤ t → ∀ f : RankMenu V → V,
    (∃ x ∈ A, ∀ i ∈ S, rankMenuChoice x i = f i) ↔
      ∃ y ∈ B, ∀ i ∈ S, rankMenuChoice y i = f i

/-- Two populations of size 2t+1, sharing all but one ranking, cannot be
distinguished from the sets of joint answers through order t. -/
def GreedyRankWeakExample : Prop :=
  ∀ t : ℕ, ∃ A B : Finset (Ballot (Fin (t+1))),
    A.card = 2*t+1 ∧ B.card = 2*t+1 ∧ (A ∩ B).card = 2*t ∧ A ≠ B ∧
    SameRankMenuPatterns t A B ∧ SameRankPatterns t A B

/-- With at least t+1 pairs of alternatives, the ambiguity persists at every
larger population size below that of the entire ranking space. -/
def GreedyRankWeakExamplePadded (I : Type*) [Fintype I] [LinearOrder I] : Prop :=
  ∀ t k : ℕ, t < Fintype.card I → 2*t+1 ≤ k → k < Fintype.card (Ballot I) →
    ∃ A B : Finset (Ballot I),
      A.card = k ∧ B.card = k ∧ (A ∩ B).card + 1 = k ∧ A ≠ B ∧
      SameRankMenuPatterns t A B ∧ SameRankPatterns t A B

/-- Disjoint populations of size 2^t give ambiguity at all orders.
This is size 2t at orders one and two. -/
def GreedyRankWeakExampleParity : Prop :=
  ∀ t : ℕ, ∃ A B : Finset (Ballot (Fin (t+1))),
    A.card = 2^t ∧ B.card = 2^t ∧ Disjoint A B ∧ A ≠ B ∧
    SameRankMenuPatterns t A B ∧ SameRankPatterns t A B

end RankingsWithoutFrequencies.Foundations.Choice
