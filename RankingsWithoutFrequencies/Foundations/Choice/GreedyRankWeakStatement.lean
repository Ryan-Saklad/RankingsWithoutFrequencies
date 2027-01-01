module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbeStatement
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-! # Recovering a finite support from the sets of observed patterns

The weak oracle of Mao and Wu, *Learning Mixtures of Permutations*,
<https://arxiv.org/pdf/2009.06784>, Definition 2.2 and Theorem 2.7, reports
which comparison patterns occur, with no multiplicities or probabilities.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- For every set of at most t binary tests, the same answer patterns occur in both
populations. Each pattern must come from one common member of the population. -/
def SameWeakPatterns {X I : Type*} (w : X → I → Bool) (t : ℕ) (A B : Finset X) : Prop :=
  ∀ S : Finset I, S.card ≤ t → ∀ f : I → Bool,
    (∃ x ∈ A, ∀ i ∈ S, w x i = f i) ↔ ∃ y ∈ B, ∀ i ∈ S, w y i = f i

/-- The right-hand alternative wins the pair. Repeated labels give a constant test. -/
def rankComparisonBit {V : Type*} [LinearOrder V] (r : Equiv.Perm V) (i : V × V) : Bool :=
  decide (r i.1 ≤ r i.2)

/-- Agreement of all sets of joint pair-comparison patterns through order t. -/
def SameRankPatterns {V : Type*} [LinearOrder V] (t : ℕ)
    (A B : Finset (Equiv.Perm V)) : Prop :=
  SameWeakPatterns rankComparisonBit t A B

/-- Distinct equally large populations with the same weak reports under separating
binary tests each contain at least 2t members, and at least 2t+1 for t ≥ 3. -/
def WeakPatternBound (X I : Type*) : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w →
    ∀ (t : ℕ) (A B : Finset X), A.card = B.card → A ≠ B → SameWeakPatterns w t A B →
      2*t ≤ A.card ∧ (3 ≤ t → 2*t + 1 ≤ A.card)

/-- A support of known size at most 2t in strict rankings is identified by the
weak comparison reports of order t ≥ 3. At all orders, size below 2t suffices. -/
def GreedyRankWeak (V : Type*) [Finite V] [LinearOrder V] : Prop :=
  ∀ (t : ℕ) (A B : Finset (Equiv.Perm V)), A.card = B.card →
    SameRankPatterns t A B → (A.card < 2*t ∨ (3 ≤ t ∧ A.card ≤ 2*t)) → A = B

end RankingsWithoutFrequencies.Foundations.Choice
