module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinPairs

/-! # Conditional projections distinguish profiles at one leaf -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {w : X → I → Bool} {P : X → Prop} {A B : Finset X}
    {E L : Finset I} {D : Fin 7 → Finset I} {t : ℕ}

/-- All individual projections of x occur in the reference population.
There need not be one member of A giving them jointly. -/
def Projected (w : X → I → Bool) (D : Fin 7 → Finset I) (A : Finset X) (x : X) : Prop :=
  ∀ j, code w (D j) x ∈ profiles w (D j) A

/-- The sum of projection sizes bounds the number of coordinates needed
to distinguish even the full product of these projected supports. -/
theorem selectors (blocks : Blocks L D t) (w : X → I → Bool) (A : Finset X) :
    ∃ S : Finset I, S.card ≤ score w D A ∧
      ∀ x y, Projected w D A x → Projected w D A y →
        (∀ i ∈ S, w y i = w x i) → code w L y = code w L x := by
  choose R bound sep using fun j => separate (profiles w (D j) A)
  let Q (j) := (R j).image Subtype.val
  refine ⟨univ.biUnion Q, card_biUnion_le.trans ?_, ?_⟩
  · exact sum_le_sum fun j _ => card_image_le.trans ((bound j).trans (Nat.sub_le _ _))
  intro x y hx hy eq
  funext i
  obtain ⟨j, hj⟩ := blocks.full _ i.2
  have same := sep j _ (hy j) _ (hx j) fun k hk =>
    eq k.1 (mem_biUnion.mpr ⟨j, mem_univ _, mem_image_of_mem _ hk⟩)
  exact congrFun same ⟨i.1, hj⟩

/-- For each word at a fixed block, retain its conditional selectors
if they fit. All retained selectors together cost at most seven times
the population size. -/
theorem conditional_selectors (blocks : Blocks L D t) (w : X → I → Bool) (A : Finset X)
    (j : Fin 7) :
    ∃ H : (↥(D j) → Bool) → Finset I,
      (∀ p, (H p).card ≤ t/2) ∧ (∑ p, (H p).card) ≤ 7*A.card ∧
      ∀ p, score w D (fibre w (D j) p A) ≤ t/2 →
        ∀ x y, Projected w D (fibre w (D j) p A) x →
          Projected w D (fibre w (D j) p A) y →
          (∀ i ∈ H p, w y i = w x i) → code w L y = code w L x := by
  let V (p) := fibre w (D j) p A
  choose S bound sep using fun p => selectors blocks w (V p)
  let H (p) := if score w D (V p) ≤ t/2 then S p else ∅
  refine ⟨H, ?_, ?_, ?_⟩
  · intro p
    unfold H
    split
    · exact (bound p).trans (by assumption)
    · simp
  · have per (p) : (H p).card ≤ 7*(V p).card := by
      unfold H
      split
      · exact (bound p).trans score_bound
      · simp
    refine (sum_le_sum fun p _ => per p).trans_eq ?_
    rw [← mul_sum]
    exact congrArg (7 * ·) (card_eq_sum_card_fiberwise (f := code w (D j))
      (t := univ) (s := A) (fun _ _ => mem_univ _)).symm
  · intro p small
    rw [show H p = S p from ite_eq_left small]
    exact sep p

/-- For one fixed block, pack the conditional selectors together.
A consistent population cannot hide a member in any small-score fibre. -/
theorem block_queries (blocks : Blocks L D t) (ht : 512 ≤ t) (depth : E.card ≤ 28)
    (loc : LocalCell w P E) (A : Finset X) (cap : A.card ≤ 2*t) (j : Fin 7) :
    ∃ Q : Finset (Finset I), Q.card ≤ 57 ∧ (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ B C, Paired w D (cell P B) A → Paired w D (cell P C) A → Agree w Q B C →
        ∀ x ∈ cell P B, score w D (fibre w (D j) (code w (D j) x) A) ≤ t/2 →
          code w L x ∈ profiles w L (cell P C) := by
  obtain ⟨H, limit, cost, sep⟩ := conditional_selectors blocks w A j
  obtain ⟨f, fit⟩ := pack univ (fun p => (H p).card) (show 0 < 57 by decide)
    (a := t/2) (fun p _ => limit p) (by omega)
  let bin (i : Fin 57) := (univ.filter fun p => f p = i).biUnion H
  let query (i) := E ∪ D j ∪ bin i
  refine ⟨univ.image query, card_image_le.trans_eq (by simp), ?_, ?_⟩
  · intro S hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    have b : (bin i).card ≤ t/2 := card_biUnion_le.trans (fit i)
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

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
