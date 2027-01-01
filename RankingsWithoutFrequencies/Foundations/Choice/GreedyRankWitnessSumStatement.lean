module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinIsolation
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # The total cost of specifying marked words -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- For any nonempty group of m marked words in a finite family W, there
are coordinate witnesses of total size at most |W| + choose(m,2) − 1.
The coordinate and alphabet types need not be finite. -/
def MarkedWitnessSum (I α : Type*) : Prop :=
  ∀ (W M : Finset (I → α)), M ⊆ W → M.Nonempty →
    ∃ R : (I → α) → Finset I,
      (∑ x ∈ M, (R x).card) + 1 ≤ W.card + M.card.choose 2 ∧
      ∀ x ∈ M, ∀ y ∈ W, (∀ i ∈ R x, y i = x i) → y = x

/-- Among m marked binary words, one is testable on at most s coordinates
if |W| < 1 + m(s+1) − choose(m,2). -/
def WeakPatternIsolation (I : Type*) : Prop :=
  ∀ (W M : Finset (I → Bool)) (s : ℕ), M ⊆ W → M.Nonempty →
    W.card + M.card.choose 2 ≤ M.card * (s+1) →
    ∃ x ∈ M, WeakJoin.Testable W x s

/-- At the first excluded size, for every 1 ≤ m ≤ s+1 there is a binary
family with m marked words all of which require s+1 coordinates. -/
def WeakPatternIsolationSharp : Prop :=
  ∀ (s m : ℕ), 1 ≤ m → m ≤ s+1 →
    ∃ W M : Finset (Fin (s+1) → Bool), M ⊆ W ∧ M.card = m ∧
      W.card + m.choose 2 = m*(s+1)+1 ∧
      ∀ x ∈ M, ∀ r : ℕ, WeakJoin.Testable W x r ↔ s+1 ≤ r

end RankingsWithoutFrequencies.Foundations.Choice
