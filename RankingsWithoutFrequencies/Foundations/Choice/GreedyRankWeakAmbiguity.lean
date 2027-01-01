module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakAmbiguityStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthExamples
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartial

@[expose] public section

/-! # Nested ambiguity and covering by smaller populations

The cap criterion expresses the group-testing equivalence of Kautz
and Singleton, *Nonrandom binary superimposed codes*, Theorems 3 and 4,
for the pools indexed by queries and answer vectors.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical symmDiff

variable {X I : Type*} {w : X → I → Bool} {t : ℕ} {A B : Finset X}

namespace SameWeakPatterns

/-- If the first support has smaller size and both sizes are at most 2t,
the larger consists of exactly one additional object. -/
theorem single_extra [DecidableEq X] (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (ht : 3 ≤ t) (le : A.card ≤ B.card)
    (small : B.card ≤ 2*t) (ne : A ≠ B) : ∃ x ∉ A, B = insert x A := by
  have miss : ¬ B ⊆ A := fun sub => ne (eq_of_subset_of_card_le sub le).symm
  have sub : A ⊆ B := by
    by_contra bad
    have := h.two_mul_add_one_le sep ht bad miss
    omega
  have lt := card_lt_card (show A ⊂ B from ⟨sub,miss⟩)
  have one : (B \ A).card = 1 := by
    have count := card_sdiff_of_subset sub
    by_contra bad
    have big := h.two_mul_le_of_symmDiff sep (by rw [private_card]; omega)
    omega
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have out := (mem_sdiff.mp (show x ∈ B \ A by rw [eq]; simp)).2
  have cover := sdiff_union_of_subset sub
  rw [eq,singleton_union] at cover
  exact ⟨x,out,cover.symm⟩

/-- An object is covered when each of its short answer vectors occurs in
the population. This is exactly when insertion preserves the replies. -/
theorem insert_iff [DecidableEq X] {x : X} :
    SameWeakPatterns w t (insert x A) A ↔
      ∀ S : Finset I, S.card ≤ t → ∃ y ∈ A, ∀ i ∈ S, w y i = w x i := by
  constructor
  · intro h S small
    exact (h S small (w x)).mp ⟨x,mem_insert_self _ _,fun _ _ => rfl⟩
  · intro cover S small f
    constructor
    · rintro ⟨z,hz,fit⟩
      rcases mem_insert.mp hz with rfl|ha
      · obtain ⟨y,hy,hyx⟩ := cover S small
        exact ⟨y,hy,fun i hi => (hyx i hi).trans (fit i hi)⟩
      · exact ⟨z,ha,fit⟩
    · rintro ⟨z,hz,fit⟩
      exact ⟨z,mem_insert_of_mem hz,fit⟩

/-- A missing object covered by a population has strictly more than t
rivals under separating tests. -/
theorem size_of_covered {x : X} (sep : Function.Injective w) (out : x ∉ A)
    (cover : ∀ S : Finset I, S.card ≤ t → ∃ y ∈ A, ∀ i ∈ S, w y i = w x i) :
    t < A.card :=
  (insert_iff.mpr cover).card_gt_of_missing sep (mem_insert_self _ _) out

end SameWeakPatterns

/-- At most two populations of size at most 2t share any reply class. -/
theorem weakPatternAmbiguity [DecidableEq X] : WeakPatternAmbiguity X I := by
  intro w sep t ht
  constructor
  · intro A B a b same ne
    rcases le_total A.card B.card with le | le
    · exact Or.inl (same.single_extra sep ht le b ne)
    · exact Or.inr (same.symm.single_extra sep ht le a ne.symm)
  · intro H small same
    have step {A B : Finset X} (a : A ∈ H) (b : B ∈ H) (ne : A ≠ B) :
        A.card + 1 = B.card ∨ B.card + 1 = A.card := by
      rcases le_total A.card B.card with le | le
      · obtain ⟨x,hx,eq⟩ := (same A a B b).single_extra sep ht le (small B b) ne
        exact Or.inl (by rw [eq,card_insert_of_notMem hx])
      · obtain ⟨x,hx,eq⟩ := (same B b A a).single_extra sep ht le (small A a) ne.symm
        exact Or.inr (by rw [eq,card_insert_of_notMem hx])
    by_contra! many
    obtain ⟨A,a,B,b,C,c,ab,ac,bc⟩ := two_lt_card.mp many
    have := step a b ab
    have := step a c ac
    have := step b c bc
    omega

/-- Identification under a cap splits into identification at the cap
and a prohibition against hiding one additional object below the cap. -/
theorem weakPatternCapCriterion : WeakPatternCapCriterion X I := by
  intro w t K
  constructor
  · intro cap
    constructor
    · intro A B a b same
      by_cases hk : 0 < K
      · exact cap A B (card_pos.mp (by omega)) (card_pos.mp (by omega)) a.le b.le same
      · rw [card_eq_zero.mp (show A.card = 0 by omega),card_eq_zero.mp (show B.card = 0 by omega)]
    · intro A x small out
      by_contra! cover
      obtain ⟨y,hy,_⟩ := cover ∅ (by simp)
      have same := SameWeakPatterns.insert_iff.mpr cover
      have eq := cap (insert x A) A (insert_nonempty _ _) ⟨y,hy⟩
        (by rw [card_insert_of_notMem out]; omega) small.le same
      exact out (eq ▸ mem_insert_self x A)
  · rintro ⟨known,expose⟩ A B _ _ a b same
    have sub {C D : Finset X} (h : SameWeakPatterns w t C D) (d : D.card < K) : C ⊆ D := by
      intro x hx
      by_contra bad
      obtain ⟨S,small,diff⟩ := expose D x d bad
      obtain ⟨y,hy,fit⟩ := (h S small (w x)).mp ⟨x,hx,fun _ _ => rfl⟩
      obtain ⟨i,hi,ne⟩ := diff y hy
      exact ne (fit i hi)
    rcases lt_or_eq_of_le a with a'|a'
    · have s := sub same.symm a'
      exact Subset.antisymm (sub same ((card_le_card s).trans_lt a')) s
    rcases lt_or_eq_of_le b with b'|b'
    · have := card_le_card (sub same b')
      omega
    exact known A B a' b' same

/-- The exact disjunctness condition at every finite number of names. -/
theorem greedyRankDisjunct {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankDisjunct V := by
  intro t d
  constructor
  · intro expose
    by_contra! bad
    obtain ⟨A,B,a,_,sub,same⟩ :=
      (greedyRankFiniteWidthExamples (V := V) t (by omega)).2.2
    obtain ⟨x,hx,out⟩ := not_subset.mp sub.2
    obtain ⟨S,small,diff⟩ := expose A x (by omega) out
    obtain ⟨y,hy,fit⟩ := (same S small (rankComparisonBit x)).mpr ⟨x,hx,fun _ _ => rfl⟩
    obtain ⟨i,hi,ne⟩ := diff y hy
    exact ne (fit i hi)
  · intro cond A x size out
    by_contra! cover
    rcases cond with le | full
    · have := SameWeakPatterns.size_of_covered rankComparisonBit_injective out cover
      omega
    · obtain ⟨S,hS,_,uniq⟩ := greedyRankConsecutive x
      obtain ⟨y,hy,fit⟩ := cover S (hS.trans full)
      exact out (uniq y fit ▸ hy)

end RankingsWithoutFrequencies.Foundations.Choice
