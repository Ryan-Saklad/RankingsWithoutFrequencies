module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinLocal
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinCost

/-! # Each terminal cell has at most one unresolved profile -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {w : X → I → Bool} {P : X → Prop} {A : Finset X}
    {E L : Finset I} {D : Fin 7 → Finset I} {t : ℕ} {W : Set (Finset X)}

/-- One pair of lists works throughout the whole transcript class. The
optional count is charged against each actual population separately. -/
def Settled (w : X → I → Bool) (P : X → Prop) (L : Finset I)
    (W : Set (Finset X)) (t : ℕ) : Prop :=
  ∃ p : Lists L, ∀ A ∈ W, Covers (profiles w L (cell P A)) (slots t (cell P A).card) p

/-- The fibre of a block word is included in every side that it specifies. -/
theorem fibre_subset {U : Finset I} {x : X} {i : I} (hi : i ∈ U) :
    fibre w U (code w U x) A ⊆ side w i (w x i) A := by
  intro y hy
  obtain ⟨ha, eq⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ha, congrFun eq ⟨i, hi⟩⟩

/-- Every word except g gives a low-score answer somewhere. The
joint query for that block settles the word. -/
theorem leaf_queries (blocks : Blocks L D t) (ht : 512 ≤ t) (depth : E.card ≤ 28)
    (loc : LocalCell w P E) (A : Finset X) (cap : A.card ≤ 2*t) (g : I → Bool)
    (light : ∀ i ∈ L, ∀ b ≠ g i, score w D (side w i b A) ≤ t/2) :
    ∃ Q : Finset (Finset I), Q.card ≤ 399 ∧ (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ B C, Paired w D (cell P B) A → Paired w D (cell P C) A → Agree w Q B C →
        (profiles w L (cell P B)).erase (fun i => g i.1) ⊆ profiles w L (cell P C) := by
  choose tests size legal recover using block_queries blocks ht depth loc A cap
  refine ⟨univ.biUnion tests, card_biUnion_le.trans ?_, ?_, ?_⟩
  · simpa using (sum_le_sum (s := univ) (fun i _ => size i))
  · intro S hs
    obtain ⟨i, _, hit⟩ := mem_biUnion.mp hs
    exact legal i S hit
  intro B C hb hc eq p hp
  obtain ⟨ne, mem⟩ := mem_erase.mp hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp mem
  obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
  obtain ⟨j, hi⟩ := blocks.full _ i.2
  have small := light i.1 i.2 _ diff
  exact recover j B C hb hc (fun S hs => eq _ (mem_biUnion.mpr ⟨j, mem_univ _, hs⟩))
    x hx ((score_mono (fibre_subset hi)).trans small)

/-- Given all paired block replies in the cell, either a split is safe
in every compatible population or the next round settles the cell. -/
theorem split_or_leaf (blocks : Blocks L D t) (ht : 512 ≤ t) (path : Path w P E W t)
    (ha : A ∈ W) (agrees : ∀ B ∈ W, Agree w (pairQueries D E) A B) :
    (∃ i, Split w P i W t) ∨
    ∃ Q : Finset (Finset I), Q.card ≤ 399 ∧ (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ B ∈ W, Settled w P L {C | C ∈ W ∧ Agree w Q B C} t := by
  by_cases h : ∃ i ∈ L, ∀ b, t/2 < score w D (side w i b (cell P A))
  · obtain ⟨i, hi, high⟩ := h
    refine Or.inl ⟨i, fun B hb b => step_bound (w := w) (D := D) ?_⟩
    exact (high b).trans_le ((pairs_seen path.loc (agrees B hb)).score_side blocks hi b)
  right
  let g (i) := decide (score w D (side w i false (cell P A)) ≤ t/2)
  have light : ∀ i ∈ L, ∀ b ≠ g i, score w D (side w i b (cell P A)) ≤ t/2 := by
    intro i hi b diff
    by_cases low : score w D (side w i false (cell P A)) ≤ t/2
    · have : b = false := by simpa [g, low] using diff
      exact this.symm ▸ low
    have : b = true := by simpa [g, low] using diff
    subst b
    exact le_of_not_gt (fun high => h ⟨i, hi, by
      rintro (_ | _)
      · exact lt_of_not_ge low
      · exact high⟩)
  have limit := path.room A ha
  obtain ⟨Q, bound, fit, transfer⟩ :=
    leaf_queries blocks ht (path.depth ⟨A, ha⟩) path.loc (cell P A) (by omega) g light
  refine ⟨Q, bound, fit, fun B hb => ?_⟩
  let v : ↥L → Bool := fun i => g i.1
  have paired (C) (hc : C ∈ W) : Paired w D (cell P C) (cell P A) :=
    pairs_seen path.loc fun S hs => (agrees C hc S hs).symm
  refine ⟨((profiles w L (cell P B)).erase v, {v}), ?_⟩
  rintro C ⟨hc, eq⟩
  refine ⟨transfer B C (paired B hb) (paired C hc) eq, ?_, ?_⟩
  · intro p hp
    by_cases hit : p = v
    · exact mem_union_right _ (mem_singleton.mpr hit)
    have back := transfer C B (paired C hc) (paired B hb) (fun S hs => (eq S hs).symm)
    exact mem_union_left _ (mem_erase.mpr ⟨hit, back (mem_erase.mpr ⟨hit, hp⟩)⟩)
  · simpa using (show 1 ≤ slots t (cell P C).card from le_max_left _ _)

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
