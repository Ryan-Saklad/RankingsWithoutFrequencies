module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallHard
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinClean

/-! # Removing up to t+1 optional words at the price of one test per removal -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {w : X → I → Bool} {W : Set (Finset X)} {L : Finset I}
    {H F : Finset (↥L → Bool)} {t k n : ℕ}

/-- The three-cell obstruction also handles one more optional word than
the query width. This covers four candidates at width three. -/
theorem find_one (confirmed : H.card < k) (cap : k ≤ 2*t)
    (few : F.card ≤ t+1) (more : tolerance t k < F.card) :
    ∃ x ∈ F, Testable (H ∪ F) x t := by
  by_cases bound : F.card ≤ t
  · exact find_testable confirmed cap bound more
  by_contra! bad
  have size := card_union_le H F
  have count := few_untestable (H := H ∪ F) (t := t) (by omega) subset_union_right bad
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < F.card by omega)
  have := two_untestable (mem_union_right H hx) (mem_union_right H hy) ne (bad x hx) (bad y hy)
  omega

/-- Charge only for candidates above the permitted tolerance. The
population bound and the same candidate list apply to every possible
population in the entering transcript class. -/
theorem prune_excess (cap : k ≤ 2*t) (pop : ∀ A ∈ W, A.card ≤ k)
    (few : F.card ≤ t+1) (bound : F.card ≤ n + tolerance t k)
    (known : ∀ A ∈ W, H ⊆ profiles w L A ∧ profiles w L A ⊆ H ∪ F) :
    Solves w W (fun A => Covers (profiles w L A) (tolerance t k)) t n := by
  induction n generalizing W H F with
  | zero =>
    exact Solves.constant (H, F) fun A ha =>
      ⟨(known A ha).1, (known A ha).2, by simpa using bound⟩
  | succ n ih =>
    by_cases done : F.card ≤ tolerance t k
    · exact Solves.constant (H, F) fun A ha => ⟨(known A ha).1, (known A ha).2, done⟩
    by_cases full : k ≤ H.card
    · refine Solves.constant (H, ∅) ?_
      intro A ha
      have mem := (known A ha).1
      have eq := eq_of_subset_of_card_le mem (card_image_le.trans ((pop A ha).trans full))
      exact ⟨mem, by simpa using eq.ge, by simp⟩
    obtain ⟨x, hx, can⟩ := find_one (lt_of_not_ge full) cap few (lt_of_not_ge done)
    obtain ⟨S, size, read⟩ := can.query w
    apply Solves.round {S} (by simpa) (k := n) (by simp [Nat.add_comm])
    intro A ha
    let K := if x ∈ profiles w L A then insert x H else H
    have lower : H ⊆ K := by unfold K; split <;> simp
    refine ih (H := K) (F := F.erase x) (fun B h => pop B h.1)
      (card_erase_le.trans few) (by rw [card_erase_of_mem hx]; omega) ?_
    rintro B ⟨hb, ans⟩
    have eq := read A B (known A ha).2 (known B hb).2 (ans S (mem_singleton_self _))
    refine ⟨?_, ?_⟩
    · unfold K
      split
      · exact insert_subset (eq.mp (by assumption)) (known B hb).1
      · exact (known B hb).1
    intro y hy
    by_cases h : y = x
    · subst y
      exact mem_union_left _ (by simp [K, eq.mpr hy])
    rcases mem_union.mp ((known B hb).2 hy) with old | opt
    · exact mem_union_left _ (lower old)
    · exact mem_union_right _ (mem_erase.mpr ⟨h, opt⟩)

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
