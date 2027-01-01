module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinPairs

@[expose] public section

/-! # One query per unordered pair of blocks in a cell -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*} {w : X → I → Bool} {P : X → Prop} {A B : Finset X}
    {E L : Finset I} {D : Fin 7 → Finset I} {t : ℕ}

/-- A diagonal projection is available from any pair containing its block. -/
noncomputable def unorderedQueries (D : Fin 7 → Finset I) (E : Finset I) :
    Finset (Finset I) :=
  (univ.filter fun z : Fin 7 × Fin 7 => z.1 < z.2).image fun z => E ∪ D z.1 ∪ D z.2

theorem unordered_fit (h : Blocks L D t) (ht : 232 ≤ t) (depth : E.card ≤ 30) :
    (unorderedQueries D E).card ≤ 21 ∧ ∀ S ∈ unorderedQueries D E, S.card ≤ t := by
  refine ⟨card_image_le.trans_eq (by decide), ?_⟩
  intro S hs
  obtain ⟨⟨j,k⟩,_,rfl⟩ := mem_image.mp hs
  change (E ∪ D j ∪ D k).card ≤ t
  have hj := h.size j
  have hk := h.size k
  exact (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))

theorem unordered_seen (loc : LocalCell w P E) (eq : Agree w (unorderedQueries D E) A B) :
    Paired w D (cell P A) (cell P B) := by
  intro j k x hx
  obtain ⟨ha, px⟩ := mem_filter.mp hx
  have read (r s : Fin 7) (lt : r < s) : ∃ y ∈ cell P B,
      code w (D r) y = code w (D r) x ∧ code w (D s) y = code w (D s) x := by
    have ans : reply w A (E ∪ D r ∪ D s) = reply w B (E ∪ D r ∪ D s) :=
      eq _ (mem_image_of_mem (fun z : Fin 7 × Fin 7 => E ∪ D z.1 ∪ D z.2)
        (mem_filter.mpr ⟨mem_univ (r,s),lt⟩))
    obtain ⟨y,hy,same⟩ := match_word ans ha
    exact ⟨y,mem_filter.mpr ⟨hy,loc _ _ px fun i hi =>
      same _ (mem_union_left _ (mem_union_left _ hi))⟩,
      funext fun i => same i.1 (mem_union_left _ (mem_union_right _ i.2)),
      funext fun i => same i.1 (mem_union_right _ i.2)⟩
  rcases lt_trichotomy j k with lt | same | gt
  · exact read j k lt
  · subst k
    by_cases first : j < 6
    · obtain ⟨y,hy,a,_⟩ := read j 6 first
      exact ⟨y,hy,a,a⟩
    obtain ⟨y,hy,_,a⟩ := read 0 j (by omega)
    exact ⟨y,hy,a,a⟩
  · obtain ⟨y,hy,a,b⟩ := read k j gt
    exact ⟨y,hy,b,a⟩

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
