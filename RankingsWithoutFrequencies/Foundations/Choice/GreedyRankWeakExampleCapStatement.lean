module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakExampleStatement

@[expose] public section

/-! # Identification when only a support cap is known -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open RankPanel.Cube

/-- Two different supports agreeing through order t must both exceed size t.
For t at least two at least one must have size t+2 or more. -/
def GreedyRankWeakExampleCap (V : Type*) [LinearOrder V] : Prop :=
  ∀ t : ℕ, ∀ A B : Finset (Equiv.Perm V), SameRankPatterns t A B → A ≠ B →
    t < A.card ∧ t < B.card ∧ (2 ≤ t → t+2 ≤ max A.card B.card)

/-- A population of t+1 rankings can be enlarged by a single ranking without
introducing any new joint menu patterns through order t. -/
def GreedyRankWeakExampleNested : Prop :=
  ∀ t : ℕ, ∃ A B : Finset (Ballot (Fin (t+1))),
    A.card = t+1 ∧ B.card = t+2 ∧ A ⊂ B ∧
    SameRankMenuPatterns t A B ∧ SameRankPatterns t A B

/-- On t+1 pairs, the largest identifiable support cap for any oracle
between pair comparisons and arbitrary menus is t+1 at orders t ≥ 2,
one at order one and zero at order zero. -/
def GreedyRankWeakExampleCapSharp : Prop :=
  ∀ (t k : ℕ) (same : Finset (Ballot (Fin (t+1))) → Finset (Ballot (Fin (t+1))) → Prop),
    (∀ A B, SameRankMenuPatterns t A B → same A B) →
    (∀ A B, same A B → SameRankPatterns t A B) →
    ((∀ A B : Finset (Ballot (Fin (t+1))), A.card ≤ k → B.card ≤ k → same A B → A = B) ↔
      k ≤ t ∨ (2 ≤ t ∧ k ≤ t+1))

end RankingsWithoutFrequencies.Foundations.Choice
