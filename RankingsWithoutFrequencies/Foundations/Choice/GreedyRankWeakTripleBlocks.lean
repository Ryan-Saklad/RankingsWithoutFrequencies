module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapThreeStatement
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Common words from blocks of two or three coordinates

Start with all pairs. In each block remove all internal pairs, replacing
them by the whole block only if it is a triple. The other pairs are
retained. Two removed pairs meeting at one coordinate always give a
retained triple, exactly the condition needed when two coordinates
are left unqueried.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakSections

open Finset

variable {I : Type*} [DecidableEq I]

private theorem away {J B : Finset I} {d : ℕ} (hd : 0 < d) {D : Finset (Finset I)}
    (sub : D ⊆ (J \ B).powersetCard d) : Disjoint (B.powersetCard d) D := by
  refine disjoint_left.mpr ?_
  intro U hu hu'
  obtain ⟨ub,num⟩ := mem_powersetCard.mp hu
  obtain ⟨x,hx⟩ := card_pos.mp (hd.trans_eq num.symm)
  exact (mem_sdiff.mp ((mem_powersetCard.mp (sub hu')).1 hx)).2 (ub hx)

/-- For a triples and b pairs, write P for the removed pairs and T
for the added triples. Their cardinality difference is 2a+b. -/
theorem removed_pairs (J : Finset I) (a b : ℕ) (size : J.card = 3*a+2*b) :
    ∃ P T : Finset (Finset I), P ⊆ J.powersetCard 2 ∧ T ⊆ J.powersetCard 3 ∧
      P.card = T.card + 2*a+b ∧
      ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → {i,j} ∈ P → {i,k} ∈ P → {i,j,k} ∈ T := by
  generalize hm : a+b = m
  induction m generalizing J a b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    exact ⟨∅,∅,empty_subset _,empty_subset _,by simp [ha,hb],by simp⟩
  | succ m ih =>
    obtain ⟨a',b',d,prev,len,shift,small⟩ :
        ∃ a' b' d : ℕ, a'+b' = m ∧ 3*a+2*b = d+(3*a'+2*b') ∧
          2*a+b = (d-1)+(2*a'+b') ∧ (d = 2 ∨ d = 3) := by
      by_cases h : a = 0
      · exact ⟨0,b-1,2,by omega,by omega,by omega,.inl rfl⟩
      · exact ⟨a-1,b,3,by omega,by omega,by omega,.inr rfl⟩
    obtain ⟨B,sub,card⟩ := exists_subset_card_eq (show d ≤ J.card by omega)
    have rest : (J \ B).card = 3*a'+2*b' := by
      have := card_sdiff_add_card_eq_card sub
      omega
    obtain ⟨P,T,hp,ht,num,close⟩ := ih _ _ _ rest prev
    have join (k : ℕ) (D : Finset (Finset I)) (hD : D ⊆ (J \ B).powersetCard k) :
        B.powersetCard k ∪ D ⊆ J.powersetCard k :=
      union_subset (powersetCard_mono sub) (hD.trans (powersetCard_mono sdiff_subset))
    refine ⟨B.powersetCard 2 ∪ P,B.powersetCard 3 ∪ T,join 2 P hp,join 3 T ht,?_,?_⟩
    · rw [card_union_of_disjoint (away (by decide) hp),
        card_union_of_disjoint (away (by decide) ht),card_powersetCard,
        card_powersetCard,card]
      have savings : d.choose 2 = d.choose 3 + (d-1) := by
        rcases small with rfl | rfl <;> decide
      omega
    · intro i j k ij ik jk hj hk
      have inside (u : I) (hu : ({i,u} : Finset I) ∈ B.powersetCard 2) : i ∈ B ∧ u ∈ B := by
        simpa [insert_subset_iff] using (mem_powersetCard.mp hu).1
      have outside (u : I) (hu : ({i,u} : Finset I) ∈ P) : i ∉ B :=
        (mem_sdiff.mp ((mem_powersetCard.mp (hp hu)).1 (mem_insert_self _ _))).2
      rcases mem_union.mp hj with hj | hj <;> rcases mem_union.mp hk with hk | hk
      · refine mem_union_left _ (mem_powersetCard.mpr
          ⟨?_,card_triple_eq_three_iff.mpr ⟨ij,ik,jk⟩⟩)
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨(inside j hj).1,(inside j hj).2,(inside k hk).2⟩
      · exact (outside k hk (inside j hj).1).elim
      · exact (outside j hj (inside k hk).1).elim
      · exact mem_union_right _ (close _ _ _ ij ik jk hj hk)

/-- On t+2 coordinates, take as many triples as possible subject to
partitioning the remainder into pairs. Every three distinct coordinates
i,j,k support a common word equal to a pair through i or the triple. -/
theorem common_blocks (J : Finset I) (t : ℕ) (size : J.card = t+2) :
    ∃ Z : Finset (Finset I), Z.card = (t+1).choose 2 + ((t-1) ⌈/⌉ 3) ∧
      (∀ U ∈ Z, 2 ≤ U.card) ∧
      ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i ≠ j → i ≠ k → j ≠ k →
        ∃ U ∈ Z, i ∈ U ∧ U ⊆ {i,j,k} := by
  obtain ⟨a,b,eq,few⟩ : ∃ a b : ℕ, J.card = 3*a+2*b ∧ b ≤ 2 := by
    by_cases h : J.card % 3 = 0
    · exact ⟨J.card/3,0,by omega,by decide⟩
    by_cases h' : J.card % 3 = 2
    · exact ⟨J.card/3,1,by omega,by decide⟩
    exact ⟨J.card/3-1,2,by omega,by decide⟩
  obtain ⟨P,T,hp,ht,num,close⟩ := removed_pairs J a b eq
  let D := J.powersetCard 2 \ P
  have sz (U : Finset I) (hu : U ∈ D) : U.card = 2 :=
    (mem_powersetCard.mp (mem_sdiff.mp hu).1).2
  have dis : Disjoint D T := disjoint_left.mpr fun U du tu =>
    (show (2 : ℕ) ≠ 3 by decide) ((sz U du).symm.trans (mem_powersetCard.mp (ht tu)).2)
  refine ⟨D ∪ T,?_,?_,?_⟩
  · have card : D.card + P.card = J.card.choose 2 := by
      rw [← card_powersetCard]
      exact card_sdiff_add_card_eq_card hp
    rw [size,Nat.choose_succ_succ' (t+1) 1,Nat.choose_one_right] at card
    rw [card_union_of_disjoint dis,Nat.ceilDiv_eq_add_pred_div]
    change D.card + P.card = t+1 + (t+1).choose 2 at card
    omega
  · intro U hu
    rcases mem_union.mp hu with hd | hT
    · exact (sz U hd).ge
    rw [(mem_powersetCard.mp (ht hT)).2]
    decide
  · intro i hi j hj k hk ij ik jk
    have pair (u) (hu : u ∈ J) (ne : i ≠ u) (no : ({i,u} : Finset I) ∉ P) :
        ({i,u} : Finset I) ∈ D ∪ T := by
      refine mem_union_left _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,card_pair ne⟩,no⟩)
      simp [insert_subset_iff,hi,hu]
    by_cases left : ({i,j} : Finset I) ∈ P
    · by_cases right : ({i,k} : Finset I) ∈ P
      · exact ⟨{i,j,k},mem_union_right _ (close _ _ _ ij ik jk left right),
          mem_insert_self _ _, Subset.refl _⟩
      exact ⟨{i,k},pair k hk ik right,mem_insert_self _ _,by simp [insert_subset_iff]⟩
    exact ⟨{i,j},pair j hj ij left,mem_insert_self _ _,by simp [insert_subset_iff]⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakSections
