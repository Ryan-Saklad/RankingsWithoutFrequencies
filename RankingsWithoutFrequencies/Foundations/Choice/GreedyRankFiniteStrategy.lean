module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteStrategyStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidth
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchWitness
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchQuery

@[expose] public section

/-! # Query trees and indistinguishability classes

Reading the whole finite family of admissible queries suffices for
any task whose valid outputs have nonempty intersection on each class.
Conversely even adaptive strategies are constant on each class.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

namespace WeakBatch

variable {X I O : Type*} {w : X → I → Bool} {W : Set (Finset X)}
  {good : Finset X → O → Prop} {t q : ℕ}

/-- On every population with the same weak patterns, a successful tree's
answer is the same valid output, regardless of its adaptive choices. -/
theorem Solves.consistency (plan : Solves w W good t q) (A : Finset X) :
    ∃ o, ∀ B ∈ W, SameWeakPatterns w t A B → good B o := by
  obtain ⟨T,cost,ok⟩ := plan
  refine ⟨T.run (reply w A),fun B hb same => ?_⟩
  have eq := T.run_congr (reply w A) (reply w B) fun S hs =>
    reply_iff.mpr same S ((cost _).2 S hs)
  rw [eq]
  exact ok B hb

/-- If each consistent class for a fixed family of queries has a common
valid output, those queries followed by a constant answer suffice. -/
theorem solves_of_agreement [Nonempty O] (Q : Finset (Finset I))
    (legal : ∀ S ∈ Q, S.card ≤ t)
    (ok : ∀ A ∈ W, ∃ o, ∀ B ∈ W, Agree w Q A B → good B o) :
    Solves w W good t Q.card := by
  apply Solves.round Q legal (k := 0) (by simp)
  intro A ha
  obtain ⟨o,h⟩ := ok A ha
  exact Solves.constant o fun B hb => h B hb.1 hb.2

/-- The classwise condition is necessary and sufficient even when
outputs outside the class of consistent populations are permitted. -/
theorem solves_iff_consistency [Finite I] [Nonempty O] :
    (∃ q, Solves w W good t q) ↔
      ∀ A ∈ W, ∃ o, ∀ B ∈ W, SameWeakPatterns w t A B → good B o := by
  constructor
  · rintro ⟨_,plan⟩ A _
    exact plan.consistency A
  · intro ok
    let _ := Fintype.ofFinite I
    let Q := univ.filter fun S : Finset I => S.card ≤ t
    refine ⟨Q.card,solves_of_agreement Q (fun _ h => (mem_filter.mp h).2) ?_⟩
    intro A ha
    obtain ⟨o,h⟩ := ok A ha
    exact ⟨o,fun B hb agree => h B hb (reply_iff.mp fun S hs =>
      agree S (mem_filter.mpr ⟨mem_univ _,hs⟩))⟩

/-- Identification of the population is the special case in which the
only valid answer is the population itself. -/
theorem solves_iff_identified [Finite I] :
    (∃ q, Solves w W (fun A o => o = A) t q) ↔
      ∀ A ∈ W, ∀ B ∈ W, SameWeakPatterns w t A B → A = B := by
  rw [solves_iff_consistency]
  constructor
  · intro ok A ha B hb same
    obtain ⟨o,h⟩ := ok A ha
    exact (h A ha (fun _ _ _ => Iff.rfl)).symm.trans (h B hb same)
  · exact fun h A ha => ⟨A,h A ha⟩

end WeakBatch

open WeakBatch

theorem weakPatternConsistency {X I O : Type*} [Finite I] [Nonempty O] :
    WeakPatternConsistency X I O :=
  fun _ _ _ _ => solves_iff_consistency

/-- Arbitrarily adaptive strategies have the same least feasible width
as identification by the entire family of replies. -/
theorem greedyRankFiniteStrategy {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankFiniteStrategy V := by
  intro k t hn hk
  obtain ⟨known,cap⟩ := greedyRankFiniteWidth (V := V) k t hn hk
  constructor
  · intro bound
    rw [solves_iff_identified,← known bound]
    exact ⟨fun h A B ha hb => h A ha B hb,fun h A ha B hb => h A B ha hb⟩
  · rw [solves_iff_identified,← cap]
    exact ⟨fun h A B a b ha hb => h A ⟨a,ha⟩ B ⟨b,hb⟩,
      fun h A ha B hb => h A B ha.1 hb.1 ha.2 hb.2⟩

end RankingsWithoutFrequencies.Foundations.Choice
