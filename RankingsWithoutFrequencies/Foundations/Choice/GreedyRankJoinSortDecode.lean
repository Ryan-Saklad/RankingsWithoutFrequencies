module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSortBuild
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbes

/-! # A sorted list of all names identifies its strict ranking -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakJoin

variable {V : Type*}

variable [LinearOrder V]

/-- Two orders sorting the same list agree on all comparisons within it. -/
theorem sorted_agree (r s : Equiv.Perm V) (xs : List V)
    (one : xs.Pairwise (fun a b => r a ≤ r b))
    (two : xs.Pairwise (fun a b => s a ≤ s b)) :
    ∀ a ∈ xs, ∀ b ∈ xs, r a ≤ r b ↔ s a ≤ s b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨rle, rtail⟩ := List.pairwise_cons.mp one
    obtain ⟨sle, stail⟩ := List.pairwise_cons.mp two
    intro a ha b hb
    rcases List.mem_cons.mp ha with ax | atail <;>
      rcases List.mem_cons.mp hb with bx | btail
    · simp [ax, bx]
    · subst a
      exact iff_of_true (rle _ btail) (sle _ btail)
    · subst b
      constructor
      · intro h
        have e := r.injective (le_antisymm h (rle _ atail))
        rw [e]
      · intro h
        have e := s.injective (le_antisymm h (sle _ atail))
        rw [e]
    · exact ih rtail stail _ atail _ btail

/-- A decoder is required to be correct only on sorted lists containing
every name. -/
theorem decode_all (V : Type*) [Fintype V] [LinearOrder V] :
    ∃ f : List V → Equiv.Perm V, ∀ xs, (∀ i, i ∈ xs) →
      ∀ r : Equiv.Perm V, xs.Pairwise (fun a b => r a ≤ r b) → f xs = r := by
  have chooseOne (xs : List V) :
      ∃ s : Equiv.Perm V, (∀ i, i ∈ xs) →
        ∀ r : Equiv.Perm V, xs.Pairwise (fun a b => r a ≤ r b) → s = r := by
    by_cases hit : ∃ s : Equiv.Perm V, xs.Pairwise (fun a b => s a ≤ s b)
    case neg => exact ⟨1, fun _ r h => (hit ⟨r, h⟩).elim⟩
    obtain ⟨s, hs⟩ := hit
    refine ⟨s, fun all r hr => rank_eq_of_comparisons _ _ ?_⟩
    exact fun a b => sorted_agree s r xs hs hr a (all a) b (all b)
  choose f ok using chooseOne
  exact ⟨f, ok⟩

end WeakJoin

open WeakJoin

/-- Within-block comparisons form a common prefix. The remaining
individual tree performs at most d merge levels and reads the resulting
order as a permutation. -/
theorem greedyRankJoinSorter {V : Type*} [Fintype V] [LinearOrder V] : GreedyRankJoinSorter V := by
  intro t d size
  let names := (univ : Finset V).toList
  have len : names.length = Fintype.card V := by simp [names]
  obtain ⟨L, fit, T, order⟩ := order_lists (t := t) (d := d) names (len.le.trans size)
  obtain ⟨decode, read⟩ := decode_all V
  refine ⟨L, fit.trans_eq (by rw [len]), fun c => (T c).map decode, ?_⟩
  intro r
  have h := order r
  simp only [QueryTree.run_map, QueryTree.depth_map]
  refine ⟨read _ ?_ r h.ranked, h.cost.trans_eq (by rw [len])⟩
  exact fun i => h.perm.mem_iff.mpr (by simp [names])

end RankingsWithoutFrequencies.Foundations.Choice
