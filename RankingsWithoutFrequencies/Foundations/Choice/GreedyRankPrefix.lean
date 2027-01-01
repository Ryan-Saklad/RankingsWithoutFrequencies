module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPrefixRead

@[expose] public section

/-! # Extending a batch through successive prefixes

At prefix L inside the target list T, C stores completed profiles on T
and U stores unresolved profiles on L. A query removes one active word.
Advancing a coordinate adds at most m−1 active words, and the final
active count remains available to the continuation as a query reserve.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*} {t k s m : ℕ}

/-- The remaining capacity bounds the union of active profiles and
restrictions of known full profiles. Only an advance can enlarge it. -/
theorem prefix_walk (w : X → I → Bool) (T : Finset I) (pos : 0 < m)
    (safe : k + 2*(m-1) + m.choose 2 ≤ m*(s+1))
    (d n : ℕ) (L : Finset I) (sub : L ⊆ T)
    (U : Finset (↥L → Bool)) (C : Finset (↥T → Bool)) (W : Set (Finset X))
    (pop : ∀ A ∈ W, A.card ≤ k)
    (known : ∀ A ∈ W, C ⊆ profiles w T A ∧
      ∀ z ∈ profiles w T A, z ∈ C ∨ restrictProfile sub z ∈ U)
    (few : (U ∪ C.image (restrictProfile sub)).card + m.choose 2 ≤ m*(s+1))
    (width : s + (T \ L).card ≤ t)
    (cost : U.card + (T \ L).card * (m-1) ≤ n)
    (fuel : U.card + (T \ L).card * m ≤ d) :
    SolvesWithReserve w W (fun A => Covers (profiles w T A) (m-1)) t n
      (fun p => p.2.card) := by
  induction d using Nat.strong_induction_on generalizing n L C W with
  | ind d ih =>
    by_cases enough : m ≤ U.card
    · let H := U ∪ C.image (restrictProfile sub)
      obtain ⟨F,hF,sz⟩ := exists_subset_card_eq enough
      have h : F ⊆ H := hF.trans subset_union_left
      obtain ⟨x,hx,can⟩ := weakPatternIsolation H F s h (card_pos.mp (sz.symm ▸ pos))
        (by rw [sz]; exact few)
      have hit := hF hx
      obtain ⟨S,small,read⟩ := can.read_all w sub width
      have bound (A) (ha : A ∈ W) : profiles w L A ⊆ H := by
        intro v hv
        obtain ⟨a,aa,rfl⟩ := mem_image.mp hv
        rcases (known A ha).2 (code w T a) (mem_image_of_mem _ aa) with old | active
        · exact mem_union_right _ (mem_image.mpr ⟨_,old,rfl⟩)
        · exact mem_union_left _ active
      have count := card_erase_add_one hit
      cases n with
      | zero => omega
      | succ n =>
        apply SolvesWithReserve.ask S small
        intro answer
        let V := {A | A ∈ W ∧ reply w A S = answer}
        by_cases live : V.Nonempty
        case neg =>
          exact SolvesWithReserve.constant (∅,∅) (Nat.zero_le _)
            fun A ha => (live ⟨A,ha⟩).elim
        obtain ⟨A,ha,eq⟩ := live
        let D := (profiles w T A).filter fun z => restrictProfile sub z = x
        let K := C ∪ D
        have correct (B) (hb : B ∈ V) :
            D = (profiles w T B).filter (fun z => restrictProfile sub z = x) :=
          read A B (bound A ha) (bound B hb.1) (eq.trans hb.2.symm)
        have next (B) (hb : B ∈ V) : K ⊆ profiles w T B ∧
            ∀ z ∈ profiles w T B, z ∈ K ∨ restrictProfile sub z ∈ U.erase x := by
          refine ⟨union_subset (known B hb.1).1 (by rw [correct B hb]; exact filter_subset _ _),?_⟩
          intro z hz
          rcases (known B hb.1).2 z hz with old | active
          · exact Or.inl (mem_union_left _ old)
          by_cases eqx : restrictProfile sub z = x
          · exact Or.inl (mem_union_right _ ((correct B hb).symm ▸ mem_filter.mpr ⟨hz,eqx⟩))
          · exact Or.inr (mem_erase.mpr ⟨eqx,active⟩)
        have shrink : U.erase x ∪ K.image (restrictProfile sub) ⊆ H := by
          intro v hv
          rcases mem_union.mp hv with h | h
          · exact mem_union_left _ (mem_of_mem_erase h)
          obtain ⟨z,hz,rfl⟩ := mem_image.mp h
          rcases mem_union.mp hz with old | extn
          · exact mem_union_right _ (mem_image_of_mem _ old)
          · exact mem_union_left _ ((mem_filter.mp extn).2.symm ▸ hit)
        refine ih ((U.erase x).card + (T \ L).card * m) (by omega) n L sub
          (U.erase x) K V (fun B hb => pop B hb.1) next ?_ width (by omega) le_rfl
        exact (Nat.add_le_add_right (card_le_card shrink) _).trans few
    by_cases done : L = T
    · subst L
      refine SolvesWithReserve.constant (C,U) (show U.card ≤ n by omega) ?_
      intro A ha
      refine ⟨(known A ha).1,?_,show U.card ≤ m-1 by omega⟩
      exact fun z hz => mem_union.mpr ((known A ha).2 z hz)
    obtain ⟨i,hi,out⟩ := not_subset.mp (show ¬ T ⊆ L from fun h => done (Subset.antisymm sub h))
    let P := insert i L
    have more : P ⊆ T := insert_subset hi sub
    let F := univ.filter fun v => forget L i v ∈ U
    have len : F.card ≤ 2*U.card := added_card U i
    have fewer : (T \ L).card = (T \ P).card + 1 := by
      have lt := card_lt_card (ssubset_insert out)
      have le := card_le_card more
      rw [card_sdiff_of_subset sub, card_sdiff_of_subset more]
      unfold P at *
      rw [card_insert_of_notMem out] at le ⊢
      omega
    rw [fewer,Nat.succ_mul] at cost fuel
    rw [fewer] at width
    by_cases live : W.Nonempty
    case neg =>
      exact SolvesWithReserve.constant (∅,∅) (Nat.zero_le _)
        fun A ha => (live ⟨A,ha⟩).elim
    obtain ⟨A,ha⟩ := live
    have ck : C.card ≤ k := (card_le_card (known A ha).1).trans (card_image_le.trans (pop A ha))
    refine ih (F.card + (T \ P).card * m) (by omega) n P more F C W pop ?_ ?_
      (by omega) (by omega) le_rfl
    · intro B hb
      refine ⟨(known B hb).1,fun z hz => ?_⟩
      exact ((known B hb).2 z hz).imp_right fun h => mem_filter.mpr ⟨mem_univ _,h⟩
    · have le := (card_union_le F (C.image (restrictProfile more))).trans
        (Nat.add_le_add len (card_image_le.trans ck))
      omega

end WeakJoin

open WeakJoin

/-- Prefix extension with a charge for each unresolved final profile. -/
theorem weakJoinPrefix {X I : Type*} : WeakJoinPrefix X I := by
  intro w t k m b s L Y prior pos batch width safe
  let W := {A : Finset X | A.card ≤ k ∧ profiles w L A ⊆ prior}
  have sub : L ⊆ L ∪ Y := subset_union_left
  have rest : ((L ∪ Y) \ L).card ≤ b := by
    refine (card_le_card ?_).trans batch
    intro i hi
    exact (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
  apply track_outputs (w := w) (W := W) (prior := prior) id monotone_id (fun A ha => ha.2)
  refine prefix_walk w (L ∪ Y) pos (k := k) (s := s) (by omega)
    (prior.card + ((L ∪ Y) \ L).card * m) _ L sub prior ∅ W
    (fun A ha => ha.1) ?_ ?_ (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right _ rest) _)
    le_rfl
  · intro A ha
    refine ⟨empty_subset _,fun z hz => Or.inr ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ha.2 (mem_image_of_mem _ hx)
  · rw [image_empty,union_empty]
    omega

end RankingsWithoutFrequencies.Foundations.Choice
