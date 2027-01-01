module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideSortStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRoundStatement

@[expose] public section

/-! # Running many individual batch procedures on a weak oracle -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Sequence WeakBatch
open scoped Classical

/-- At each profile on L a finite collection of individual decision
trees suffices to distinguish all compatible objects in D. Their depths
are at most d, and their separate per-round allowances sum to at most m.
The collection may depend on the profile. -/
def WeakJoin.ParallelIdentification {X I : Type*} (J : Type*) (w : X → I → Bool)
    (D : Set X) (L : Finset I) (m d : ℕ) : Prop :=
  ∀ x ∈ D, ∃ (F : Finset J) (c : J → ℕ)
    (T : J → QueryTree (Finset I) (I → Bool) (I → Bool)),
    (∑ j ∈ F, c j) ≤ m ∧
    (∀ y ∈ D, code w L y = code w L x → ∀ j ∈ F,
      (T j).depth (WeakJoin.parallelBits (w y)) ≤ d ∧
      ∀ S ∈ (T j).queries (WeakJoin.parallelBits (w y)), S.card ≤ c j) ∧
    ∀ y ∈ D, code w L y = code w L x → ∀ z ∈ D, code w L z = code w L x →
      (∀ j ∈ F, (T j).run (WeakJoin.parallelBits (w y)) =
        (T j).run (WeakJoin.parallelBits (w z))) → y = z

open WeakJoin

/-- Given the full current profile support, phase-by-phase simulation
of an arbitrary collection of individual procedures needs at most
⌈km/t⌉ rounds per individual step, with 1913 weak queries per round. -/
def WeakJoinParallelTransfer (X I J : Type*) : Prop :=
  ∀ (w : X → I → Bool) (t k m d : ℕ) (L : Finset I)
    (W : Set (Finset X)) (A : Finset X) (D : Set X),
    0 < t → k ≤ t → A ∈ W →
    (∀ B ∈ W, B.card ≤ k ∧ (B : Set X) ⊆ D ∧ profiles w L B = profiles w L A) →
    ParallelIdentification J w D L m d →
    Solves w W (fun B out => out = B) t (1913 * ((k*m) ⌈/⌉ t) * d)

end RankingsWithoutFrequencies.Foundations.Choice
