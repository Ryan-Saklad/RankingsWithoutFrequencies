module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinFixed
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeak

/-! # Extending a weak comparison report -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin Finset

/-- The extension cost is independent of the length of the prior list. -/
theorem weakJoinExtend {X I : Type*} : WeakJoinExtend X I :=
  fun w => ⟨WeakJoin.extend w, WeakJoin.final w⟩

variable {V : Type*} [LinearOrder V]

/-- Lifting paired projections works for any tests of pair preferences. -/
theorem greedyRankJoin : GreedyRankJoin V := weakJoinExtend rankComparisonBit

/-- Asking one orientation per unordered pair suffices to separate all
strict rankings, at a cost linear in the number of batches. -/
theorem greedyRankJoinFixed [Fintype V] : GreedyRankJoinFixed V := by
  intro t k n ht cap len
  let L := univ.filter fun i : V × V => i.1 < i.2
  have count : L.card ≤ (powersetCard 2 (univ : Finset V)).card := by
    apply card_le_card_of_injOn (fun i : V × V => ({i.1, i.2} : Finset V))
    · intro i hi
      exact mem_powersetCard.mpr ⟨subset_univ _, card_pair_eq_two_iff.mpr (mem_filter.mp hi).2.ne⟩
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd eq
    have first : a < b := (mem_filter.mp hab).2
    have second : c < d := (mem_filter.mp hcd).2
    change ({a,b} : Finset V) = {c,d} at eq
    have ha : a ∈ ({c,d} : Finset V) := eq ▸ mem_insert_self _ _
    have hb : b ∈ ({c,d} : Finset V) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at ha hb
    grind
  rw [card_powersetCard, card_univ] at count
  refine weakJoinFixed rankComparisonBit t k n L ht cap (count.trans len) ?_
  intro r s same
  have forward (a b : V) (h : a < b) : r a ≤ r b ↔ s a ≤ s b := by
    have eq := congrFun same ⟨(a,b), mem_filter.mpr ⟨mem_univ _, h⟩⟩
    simpa [WeakBatch.code, rankComparisonBit] using eq
  apply rank_eq_of_comparisons
  intro a b
  rcases lt_trichotomy a b with h | rfl | h
  · exact forward a b h
  · simp
  · simpa [not_le, lt_iff_le_and_ne, r.injective.ne h.ne.symm, s.injective.ne h.ne.symm]
      using not_congr (forward b a h)

end RankingsWithoutFrequencies.Foundations.Choice
