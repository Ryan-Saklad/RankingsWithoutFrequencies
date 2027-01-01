module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinFixedStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinProjection

/-! # Iterating a support extension -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {L : Finset I} {t k n : ℕ}

/-- A long fixed list has the same tolerance as a single batch.
Only the upper list is needed to choose the next compression. -/
theorem fixed_profiles (w : X → I → Bool) (ht : 512 ≤ t) (cap : k ≤ 2*t)
    (len : L.card ≤ (n+1)*t) :
    Solves w {A | A.card ≤ k}
      (fun A => Covers (profiles w L A) (tolerance t k)) t (14000*(n+1)) := by
  induction n generalizing L with
  | zero =>
    simp at len
    exact short_clean w ht cap (by omega)
  | succ n ih =>
    obtain ⟨Y, sub, size⟩ := exists_subset_card_eq (min_le_right t L.card)
    have rest : (L \ Y).card ≤ (n+1)*t := by
      rw [card_sdiff_of_subset sub, size]
      rw [Nat.succ_mul] at len
      omega
    refine follow (ih rest) (fun _ h => h) (k := 14000) (by omega) ?_
    intro p
    by_cases few : (p.1 ∪ p.2).card ≤ 2*t+1
    · have plan := extend w t k (L \ Y) Y (p.1 ∪ p.2) ht cap
        (size.le.trans (min_le_left _ _)) few
      rw [sdiff_union_of_subset sub] at plan
      obtain ⟨T, legal, ok⟩ := plan
      exact ⟨T, legal, fun A h => ok A ⟨h.1, h.2.2.1⟩⟩
    · exact Solves.constant (∅, ∅) fun _ h => (few (h.2.next_size h.1 cap)).elim

end WeakJoin

open WeakJoin

/-- Recover the original population whenever the list separates every
pair of individuals. No enumeration of the ambient space is needed. -/
theorem weakJoinFixed {X I : Type*} : WeakJoinFixed X I := by
  intro w t k n L ht cap len inj
  have plan := fixed_profiles w ht cap len
  refine follow plan (fun _ h => h.1) (k := 0) (le_refl _) ?_
  intro p
  by_cases hit : ∃ B, profiles w L B = close k p
  · obtain ⟨B, hb⟩ := hit
    refine Solves.constant B ?_
    rintro A ⟨⟨_, size⟩, hp⟩
    have h := hp.close_eq (size.imp_right fun count => (card_image_of_injective A inj).trans count)
    exact image_injective inj (hb.trans h)
  · refine Solves.constant ∅ ?_
    rintro A ⟨⟨_, size⟩, hp⟩
    exact (hit ⟨A, (hp.close_eq
      (size.imp_right fun count => (card_image_of_injective A inj).trans count)).symm⟩).elim

end RankingsWithoutFrequencies.Foundations.Choice
