module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWitnessSumStatement

@[expose] public section

/-! # Extending a list of profiles with a budget for further queries -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch WeakJoin
open scoped Classical

/-- A deterministic weak-query tree leaves a specified reserve for a
continuation, depending on the output. Its depth plus this reserve
fits the budget even for inconsistent replies. -/
def WeakBatch.SolvesWithReserve {X I O : Type*} (w : X → I → Bool)
    (W : Set (Finset X)) (good : Finset X → O → Prop) (t n : ℕ) (reserve : O → ℕ) : Prop :=
  ∃ T : QueryTree (Finset I) (Set (I → Bool)) O,
    (∀ r, T.depth r + reserve (T.run r) ≤ n ∧ ∀ S ∈ T.queries r, S.card ≤ t) ∧
    ∀ A ∈ W, good A (T.run (reply w A))

/-- All reported profiles, even the unresolved ones, are realizable
extensions of old candidates. The two output lists are disjoint. -/
def WeakJoin.Tracks {X I : Type*} (w : X → I → Bool) {L T : Finset I}
    (prior : Finset (↥L → Bool)) (p : Lists T) : Prop :=
  Disjoint p.1 p.2 ∧
    ∀ v ∈ p.1 ∪ p.2, ∃ x, code w L x ∈ prior ∧ code w T x = v

/-- With at most b new coordinates and s further places per query, isolate
an active profile in the current prefix until fewer than m remain. The
queries plus the final optional count cost at most |prior|+b(m−1).
The support cap k need not be below the width threshold. -/
def WeakJoinPrefix (X I : Type*) : Prop :=
  ∀ (w : X → I → Bool) (t k m b s : ℕ) (L Y : Finset I) (prior : Finset (↥L → Bool)),
    0 < m → Y.card ≤ b → s+b ≤ t →
    max prior.card (k+2*(m-1)) + m.choose 2 ≤ m*(s+1) →
    SolvesWithReserve w {A | A.card ≤ k ∧ profiles w L A ⊆ prior}
      (fun A p => Covers (profiles w (L ∪ Y) A) (m-1) p ∧ Tracks w prior p)
      t (prior.card+b*(m-1)) (fun p => p.2.card)

end RankingsWithoutFrequencies.Foundations.Choice
