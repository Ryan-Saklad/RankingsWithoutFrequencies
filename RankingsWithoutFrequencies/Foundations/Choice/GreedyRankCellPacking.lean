module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinLeaf

@[expose] public section

/-! # Packing conditional selectors at the cost of a cell's own size -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*} {w : X → I → Bool} {P : X → Prop}
    {E L : Finset I} {D : Fin 7 → Finset I} {t : ℕ}

/-- The fixed block of a conditional support contributes no selectors.
Each other block uses at most one per individual. -/
theorem fibre_selectors (blocks : Blocks L D t) (w : X → I → Bool) (A : Finset X)
    (j : Fin 7) (p : ↥(D j) → Bool) :
    let V := fibre w (D j) p A
    ∃ S : Finset I, S.card ≤ score w D V ∧ S.card ≤ 6*V.card ∧
      ∀ x y, Projected w D V x → Projected w D V y →
        (∀ i ∈ S, w y i = w x i) → code w L y = code w L x := by
  intro V
  choose R bound sep using fun k => separate (profiles w (D k) V)
  let Q (k) := (R k).image Subtype.val
  have size (k) : (Q k).card ≤ (profiles w (D k) V).card :=
    card_image_le.trans ((bound k).trans (Nat.sub_le _ _))
  have zero : (Q j).card = 0 := by
    have sub : profiles w (D j) V ⊆ {p} := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_singleton.mpr (mem_filter.mp hx).2
    have one := (card_le_card sub).trans_eq (card_singleton _)
    have le := (show (Q j).card ≤ (R j).card from card_image_le).trans (bound j)
    omega
  refine ⟨univ.biUnion Q,card_biUnion_le.trans (sum_le_sum fun k _ => size k),
    card_biUnion_le.trans ?_,?_⟩
  · rw [← sum_erase_add univ _ (mem_univ j),zero,Nat.add_zero]
    have le : ∑ k ∈ univ.erase j, (Q k).card ≤ ∑ _ ∈ univ.erase j, V.card :=
      sum_le_sum fun k _ => (size k).trans card_image_le
    simpa using le
  intro x y hx hy eq
  funext i
  obtain ⟨k,hk⟩ := blocks.full _ i.2
  have same := sep k _ (hy k) _ (hx k) fun r hr =>
    eq r.1 (mem_biUnion.mpr ⟨k,mem_univ _,mem_image_of_mem _ hr⟩)
  exact congrFun same ⟨i.1,hk⟩

/-- For each word at a fixed block, retain its conditional selectors
if they fit. All retained selectors together cost at most six times
the population size. -/
theorem light_selectors (blocks : Blocks L D t) (w : X → I → Bool) (A : Finset X)
    (j : Fin 7) :
    ∃ H : (↥(D j) → Bool) → Finset I,
      (∀ p, (H p).card ≤ 7*t/16) ∧ (∑ p, (H p).card) ≤ 6*A.card ∧
      ∀ p, score w D (fibre w (D j) p A) ≤ 7*t/16 →
        ∀ x y, Projected w D (fibre w (D j) p A) x →
          Projected w D (fibre w (D j) p A) y →
          (∀ i ∈ H p, w y i = w x i) → code w L y = code w L x := by
  let V (p) := fibre w (D j) p A
  choose S bound subcost sep using fun p => fibre_selectors blocks w A j p
  let H (p) := if score w D (V p) ≤ 7*t/16 then S p else ∅
  refine ⟨H, ?_, ?_, ?_⟩
  · intro p
    unfold H
    split
    · exact (bound p).trans (by assumption)
    · simp
  · have per (p) : (H p).card ≤ 6*(V p).card := by
      unfold H
      split
      · exact subcost p
      · simp
    refine (sum_le_sum fun p _ => per p).trans_eq ?_
    rw [← mul_sum]
    exact congrArg (6 * ·) (card_eq_sum_card_fiberwise (f := code w (D j))
      (t := univ) (s := A) (fun _ _ => mem_univ _)).symm
  · intro p small
    rw [show H p = S p from ite_eq_left small]
    exact sep p

/-- With capacity rounded up to the next integer, each block fits
in one query plus its proportional share of the leaf budget. -/
theorem packing_budget {n : ℕ} (ht : 232 ≤ t) :
    2*(6*n) ≤ (192*n/(7*t)+1)*((7*t+15)/16) := by
  let b := 192*n/(7*t)+1
  have upper : 192*n < b*(7*t) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 7*t)).mp (Nat.lt_succ_self _)
  have fit := Nat.mul_le_mul_left b (by omega : 7*t ≤ ((7*t+15)/16)*16)
  rw [← Nat.mul_assoc b ((7*t+15)/16) 16] at fit
  change 2*(6*n) ≤ b*((7*t+15)/16)
  omega

/-- For one fixed block, pack the conditional selectors together.
A consistent population cannot hide a member in any small-score fibre. -/
theorem packed_block_queries (blocks : Blocks L D t) (ht : 232 ≤ t) (depth : E.card ≤ 30)
    (loc : LocalCell w P E) (A : Finset X) (j : Fin 7) :
    ∃ Q : Finset (Finset I), Q.card ≤ 192*A.card/(7*t)+1 ∧ (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ B C, Paired w D (cell P B) A → Paired w D (cell P C) A → Agree w Q B C →
        ∀ x ∈ cell P B, score w D (fibre w (D j) (code w (D j) x) A) ≤ 7*t/16 →
          code w L x ∈ profiles w L (cell P C) := by
  obtain ⟨H, limit, cost, sep⟩ := light_selectors blocks w A j
  obtain ⟨f, fit⟩ := pack univ (fun p => (H p).card) (Nat.succ_pos (192*A.card/(7*t)))
    (a := (7*t+15)/16) (fun p _ => by have := limit p; omega)
    ((Nat.mul_le_mul_left 2 cost).trans (packing_budget ht))
  let bin (i : Fin (192*A.card/(7*t)+1)) := (univ.filter fun p => f p = i).biUnion H
  let query (i) := E ∪ D j ∪ bin i
  refine ⟨univ.image query, card_image_le.trans_eq (by simp), ?_, ?_⟩
  · intro S hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    have b : (bin i).card ≤ (7*t+15)/16 := card_biUnion_le.trans (fit i)
    have len := blocks.size j
    exact (card_union_le (E ∪ D j) (bin i)).trans
      ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))
  intro B C hb hc eq x hx small
  let p := code w (D j) x
  have ans := eq (query (f p)) (mem_image_of_mem _ (mem_univ _))
  obtain ⟨bx, px⟩ := mem_filter.mp hx
  obtain ⟨y, cy, same⟩ := match_word ans bx
  have py := loc _ _ px fun i hi => same _ (mem_union_left _ (mem_union_left _ hi))
  have yp : code w (D j) y = p := funext fun i =>
    same _ (mem_union_left _ (mem_union_right _ i.2))
  have hy : y ∈ cell P C := mem_filter.mpr ⟨cy, py⟩
  refine mem_image.mpr ⟨y, hy,
    sep p small x y (fun k => hb.project j k hx) ?_ ?_⟩
  · intro k
    rw [← yp]
    exact hc.project j k hy
  · intro i hi
    exact same _ (mem_union_right _ (mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_univ _, rfl⟩, hi⟩))

/-- Every word except g gives a low-score answer somewhere. The
joint query for that block settles the word. -/
theorem packed_leaf_queries (blocks : Blocks L D t) (ht : 232 ≤ t) (depth : E.card ≤ 30)
    (loc : LocalCell w P E) (A : Finset X) (g : I → Bool)
    (light : ∀ i ∈ L, ∀ b ≠ g i, score w D (side w i b A) ≤ 7*t/16) :
    ∃ Q : Finset (Finset I), Q.card ≤ 7 + 192*A.card/t ∧ (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ B C, Paired w D (cell P B) A → Paired w D (cell P C) A → Agree w Q B C →
        (profiles w L (cell P B)).erase (fun i => g i.1) ⊆ profiles w L (cell P C) := by
  choose tests size legal recover using packed_block_queries blocks ht depth loc A
  refine ⟨univ.biUnion tests, card_biUnion_le.trans ?_, ?_, ?_⟩
  · refine (sum_le_sum fun i _ => size i).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have le : 7*(192*A.card/(7*t)) ≤ 192*A.card/t := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < t),Nat.mul_comm 7 (192*A.card/(7*t)), Nat.mul_assoc]
      exact Nat.div_mul_le_self _ _
    omega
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

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
