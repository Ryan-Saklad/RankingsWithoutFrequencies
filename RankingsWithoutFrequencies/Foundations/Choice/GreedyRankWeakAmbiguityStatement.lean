module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakStatement

@[expose] public section

/-! # Ambiguity in the absence of exact support size -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- At width t ≥ 3, indistinguishable supports of size at most 2t either
coincide or differ by inserting one object. A family of such supports
with identical weak replies has at most two members. -/
def WeakPatternAmbiguity (X I : Type*) [DecidableEq X] : Prop :=
  ∀ (w : X → I → Bool), Function.Injective w → ∀ t : ℕ, 3 ≤ t →
    (∀ A B : Finset X, A.card ≤ 2*t → B.card ≤ 2*t →
      SameWeakPatterns w t A B → A ≠ B →
      (∃ x ∉ A, B = insert x A) ∨ (∃ y ∉ B, A = insert y B)) ∧
    (∀ H : Finset (Finset X), (∀ A ∈ H, A.card ≤ 2*t) →
      (∀ A ∈ H, ∀ B ∈ H, SameWeakPatterns w t A B) → H.card ≤ 2)

/-- A size cap K is identified exactly when size K is identified and no
absent object is covered by a population of size strictly below K.
The cover condition asks that one such object can always be distinguished
from all those present in a single query of width at most t. -/
def WeakPatternCapCriterion (X I : Type*) : Prop :=
  ∀ (w : X → I → Bool) (t K : ℕ),
    (∀ A B : Finset X, A.Nonempty → B.Nonempty → A.card ≤ K → B.card ≤ K →
      SameWeakPatterns w t A B → A = B) ↔
    (∀ A B : Finset X, A.card = K → B.card = K → SameWeakPatterns w t A B → A = B) ∧
    (∀ (A : Finset X) (x : X), A.card < K → x ∉ A →
      ∃ S : Finset I, S.card ≤ t ∧ ∀ y ∈ A, ∃ i ∈ S, w y i ≠ w x i)

/-- For the pools given by each comparison query and each reply vector,
no ranking is covered by at most d others exactly when d ≤ t or t ≥ n−1. -/
def GreedyRankDisjunct (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ t d : ℕ, (∀ (A : Finset (Equiv.Perm V)) (x : Equiv.Perm V), A.card ≤ d → x ∉ A →
    ∃ S : Finset (V × V), S.card ≤ t ∧ ∀ y ∈ A, ∃ i ∈ S,
      rankComparisonBit y i ≠ rankComparisonBit x i) ↔
    d ≤ t ∨ Fintype.card V - 1 ≤ t

end RankingsWithoutFrequencies.Foundations.Choice
