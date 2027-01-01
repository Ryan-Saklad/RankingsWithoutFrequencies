module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakHiddenStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakUnits
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFiniteWidthEncoding
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Private rankings invisible to comparisons

Every subset of the private rankings has the same projections once the
common part is present. This stronger form allows a different private
subset to be chosen against each estimate.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

variable {X I : Type*} [DecidableEq X] {w : X → I → Bool}
    {t : ℕ} {Z U : Finset X}

namespace SameWeakPatterns

/-- Any two subsets of a hidden family may be added to any superset
of the common part. -/
theorem hidden_subsets (h : SameWeakPatterns w t (Z ∪ U) Z)
    {C L R : Finset X} (pad : Z ⊆ C) (left : L ⊆ U) (right : R ⊆ U) :
    SameWeakPatterns w t (C ∪ L) (C ∪ R) := by
  intro S hs f
  have step (D E : Finset X) (sub : D ⊆ U)
      (hit : ∃ x ∈ C ∪ D, ∀ i ∈ S, w x i = f i) :
      ∃ x ∈ C ∪ E, ∀ i ∈ S, w x i = f i := by
    obtain ⟨x, hx, fit⟩ := hit
    rcases mem_union.mp hx with hc | hd
    · exact ⟨x, mem_union_left _ hc, fit⟩
    obtain ⟨y, hy, ok⟩ := (h S hs f).mp ⟨x, mem_union_right _ (sub hd), fit⟩
    exact ⟨y, mem_union_left _ (pad hy), ok⟩
  exact ⟨step L R left, step R L right⟩

/-- Private subsets can be divided in any prescribed sizes while keeping
the entire common part fixed. -/
theorem hidden_partition (h : SameWeakPatterns w t (Z ∪ U) Z)
    (away : Disjoint Z U) {a b : ℕ} (room : a+b ≤ U.card) :
    ∃ A B : Finset X, SameWeakPatterns w t A B ∧
      (A \ B).card = a ∧ (B \ A).card = b ∧ A ∩ B = Z := by
  obtain ⟨L, left, szL⟩ := exists_subset_card_eq (show a ≤ U.card by omega)
  obtain ⟨R, rest, szR⟩ := exists_subset_card_eq
    (show b ≤ (U \ L).card by rw [card_sdiff_of_subset left]; omega)
  have right : R ⊆ U := rest.trans sdiff_subset
  have common : (Z ∪ L) ∩ (Z ∪ R) = Z := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨l,r⟩ => l.elim id (fun xl =>
      r.elim id (fun xr => ((mem_sdiff.mp (rest xr)).2 xl).elim)),
      fun hx => ⟨Or.inl hx,Or.inl hx⟩⟩
  refine ⟨Z ∪ L, Z ∪ R, h.hidden_subsets Subset.rfl left right, ?_, ?_, common⟩
  · have := card_sdiff_add_card_inter (Z ∪ L) (Z ∪ R)
    rw [common, card_union_of_disjoint (away.mono_right left)] at this
    omega
  · have := card_sdiff_add_card_inter (Z ∪ R) (Z ∪ L)
    rw [inter_comm, common, card_union_of_disjoint (away.mono_right right)] at this
    omega

end SameWeakPatterns

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The embedding of finite binary words into rankings transports a
whole hidden family, preserving the two cardinalities and disjointness. -/
theorem weakHiddenRankings {I : Type*} [Fintype I] [DecidableEq I]
    (room : Fintype.card I < Fintype.card V) {Z U : Finset (Finset I)}
    (away : Disjoint Z U) (h : SameWeakPatterns weakSetBit t (Z ∪ U) Z) :
    ∃ C D : Finset (Equiv.Perm V), C.card = Z.card ∧ D.card = U.card ∧
      Disjoint C D ∧ SameRankPatterns t (C ∪ D) C := by
  obtain ⟨e, transfer⟩ := greedyRankFiniteWidthEncoding weakSetBit weakSetBit_injective room
  have same := (transfer t _ _).mpr h
  rw [map_union] at same
  exact ⟨Z.map e, U.map e, card_map e, card_map e, (disjoint_map e).mpr away, same⟩

/-- A hidden set of m ≤ t+1 rankings with the least possible common part. -/
theorem weakHiddenRankUnits (t m : ℕ) (room : t+2 ≤ Fintype.card V) (few : m ≤ t+1) :
    ∃ Z U : Finset (Equiv.Perm V), U.card = m ∧ Disjoint Z U ∧
      2 * Z.card + m*(m+1) = 2*(m*(t+1)+1) ∧ SameRankPatterns t (Z ∪ U) Z := by
  obtain ⟨Z,U,size,away,count,h⟩ := weakHiddenUnits t m (Fintype.card_fin (t+1)) few
  obtain ⟨C,D,c,d,dis,same⟩ := weakHiddenRankings (V := V)
    (by rw [Fintype.card_fin]; omega) away h
  exact ⟨C,D,d.trans size,dis,by rwa [c],same⟩

private theorem endpoint_rankings (t : ℕ) (room : t+2 ≤ Fintype.card V) :
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
      (A \ B).card = t+1 ∧ (B \ A).card = 1 ∧
      2*(A ∩ B).card + (t+1+1)*(t+1+1+1) = 2*((t+1+1)*(t+1)+1) := by
  obtain ⟨Z,U,len,dis,z,u,count,h⟩ := weakHiddenEndpoint t (Fintype.card_fin (t+1))
  obtain ⟨e, transfer⟩ := greedyRankFiniteWidthEncoding (V := V) (I := Fin (t+1))
    weakSetBit weakSetBit_injective (by rw [Fintype.card_fin]; omega)
  have common : (Z ∪ U) ∩ insert ∅ Z = Z := by
    ext x
    simp only [mem_inter, mem_union, mem_insert]
    exact ⟨fun ⟨hu,hz⟩ => hz.elim (fun eq => hu.elim id (fun hx => (u (eq ▸ hx)).elim)) id,
      fun hx => ⟨Or.inl hx,Or.inr hx⟩⟩
  have size := card_sdiff_add_card_inter (Z ∪ U) (insert ∅ Z)
  have size' := card_sdiff_add_card_inter (insert ∅ Z) (Z ∪ U)
  rw [common, card_union_of_disjoint dis, len] at size
  rw [inter_comm, common, card_insert_of_notMem z] at size'
  refine ⟨(Z ∪ U).map e, (insert ∅ Z).map e, (transfer t _ _).mpr h, ?_, ?_, ?_⟩
  · rw [← Finset.map_sdiff, card_map]
    omega
  · rw [← Finset.map_sdiff, card_map]
    omega
  · rw [← map_inter, card_map, common, count, Nat.two_mul_choose_two, Nat.add_sub_cancel]
    nlinarith

/-- Every division through t+1 private rankings, and the endpoint with
t+2 private rankings, attain the common-part inequality on n ≥ t+2 names. -/
theorem greedyRankWeakHidden : GreedyRankWeakHidden V := by
  intro t room
  constructor
  · intro a b _ choice
    rcases choice with few | ⟨rfl,rfl⟩
    · obtain ⟨Z,U,size,away,count,h⟩ := weakHiddenRankUnits t (a+b) room few
      obtain ⟨A,B,same,left,right,common⟩ := SameWeakPatterns.hidden_partition h away size.ge
      exact ⟨A,B,same,left,right,by rwa [common]⟩
    · exact endpoint_rankings t room
  · intro r _ few
    obtain ⟨Z,U,size,away,count,h⟩ := weakHiddenRankUnits t (2*r) room few
    obtain ⟨A,B,same,left,right,common⟩ := SameWeakPatterns.hidden_partition h away
      (show r+r ≤ U.card by omega)
    have a := card_sdiff_add_card_inter A B
    have b := card_sdiff_add_card_inter B A
    rw [left, common] at a
    rw [right, inter_comm, common] at b
    exact ⟨A,B,same,a.symm.trans b,left,by nlinarith only [count,a]⟩

end RankingsWithoutFrequencies.Foundations.Choice
