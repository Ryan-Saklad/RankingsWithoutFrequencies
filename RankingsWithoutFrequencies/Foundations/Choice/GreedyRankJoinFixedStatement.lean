module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinStatement

/-! # Determining a population from a fixed separating list -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- An arbitrary separating list covered by n+1 batches costs no more
than 14000 queries per batch. The population size is known or bounded
by t+1. The output is the actual population. -/
def WeakJoinFixed (X I : Type*) : Prop :=
  ∀ (w : X → I → Bool) (t k n : ℕ) (L : Finset I), 512 ≤ t → k ≤ 2*t →
    L.card ≤ (n+1)*t → Function.Injective (code w L) →
    Solves w {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (14000*(n+1))

/-- Apply list recovery to all unordered pairs, with one orientation
per pair. The query budget applies for any size cap k ≤ t+1 and for
any known size k ≤ 2t. -/
def GreedyRankJoinFixed (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  ∀ (t k n : ℕ), 512 ≤ t → k ≤ 2*t → (Fintype.card V).choose 2 ≤ (n+1)*t →
    Solves (rankComparisonBit (V := V)) {A | A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
      (fun A out => out = A) t (14000*(n+1))

end RankingsWithoutFrequencies.Foundations.Choice
