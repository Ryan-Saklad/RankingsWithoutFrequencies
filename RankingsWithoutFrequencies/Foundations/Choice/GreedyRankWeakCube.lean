module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCubeStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeak
import Mathlib.Tactic.Tauto

@[expose] public section

/-! # Weak reports on a cube of dimension one greater than the width

A private word and a specified omitted coordinate force its neighbor
across that coordinate on the opposite side. Conversely, color the
private words by parity, putting their external neighbors on both sides.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped symmDiff

variable {I : Type*} [DecidableEq I] [Fintype I] {A B : Finset (Finset I)} {t : ℕ}

theorem mem_weakCubeBoundary {M : Finset (Finset I)} {z : Finset I} :
    z ∈ weakCubeBoundary M ↔ (∃ x ∈ M, ∃ i : I, x ∆ {i} = z) ∧ z ∉ M := by
  simp [weakCubeBoundary]

/-- Omitting just i, a private word must be matched by its neighbor. -/
theorem SameWeakPatterns.neighbor (h : SameWeakPatterns weakSetBit t A B)
    (size : Fintype.card I = t+1) {x : Finset I} (hx : x ∈ A \ B) (i : I) :
    x ∆ {i} ∈ B := by
  let L := (univ : Finset I).erase i
  have len : L.card ≤ t := by simp [L,size]
  obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
  obtain ⟨y,yb,eq⟩ := (h L len (weakSetBit x)).mp ⟨x,xa,fun _ _ => rfl⟩
  have same (j : I) (ne : j ≠ i) : j ∈ y ↔ j ∈ x :=
    decide_eq_decide.mp (eq j (mem_erase.mpr ⟨ne,mem_univ _⟩))
  have diff : ¬ (i ∈ y ↔ i ∈ x) := by
    intro bad
    have e : y = x := by
      ext j
      by_cases hj : j = i
      · exact hj.symm ▸ bad
      exact same j hj
    exact xb (e ▸ yb)
  have e : x ∆ {i} = y := by
    ext j
    rw [mem_symmDiff,mem_singleton]
    by_cases hj : j = i
    · subst j
      tauto
    rw [same j hj]
    tauto
  rwa [e]

/-- Every assignment of private words to sides is a collision precisely
when all neighbors of every private word occur on the other side. -/
theorem weakSetPattern_iff_neighbors (size : Fintype.card I = t+1) :
    SameWeakPatterns weakSetBit t A B ↔
      (∀ x ∈ A \ B, ∀ i : I, x ∆ {i} ∈ B) ∧
      (∀ x ∈ B \ A, ∀ i : I, x ∆ {i} ∈ A) := by
  refine ⟨fun h => ⟨fun _ hx => h.neighbor size hx,fun _ hx => h.symm.neighbor size hx⟩,?_⟩
  rintro ⟨left,right⟩ L len g
  obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (univ : Finset I).card by rw [card_univ,size]; omega)
  have step (C D : Finset (Finset I)) (side : ∀ x ∈ C \ D, ∀ j : I, x ∆ {j} ∈ D)
      (hit : ∃ x ∈ C, ∀ j ∈ L, weakSetBit x j = g j) :
      ∃ y ∈ D, ∀ j ∈ L, weakSetBit y j = g j := by
    obtain ⟨x,hx,eq⟩ := hit
    by_cases old : x ∈ D
    · exact ⟨x,old,eq⟩
    refine ⟨x ∆ {i},side x (mem_sdiff.mpr ⟨hx,old⟩) i,fun j hj => ?_⟩
    have ne : j ≠ i := fun e => out (e ▸ hj)
    rw [← eq j hj]
    simp [weakSetBit,mem_symmDiff,ne]
  exact ⟨step A B left,step B A right⟩

omit [Fintype I] in
private theorem flip_parity (x : Finset I) (i : I) :
    (x ∆ {i}).card % 2 = 0 ↔ ¬ x.card % 2 = 0 := by
  by_cases hi : i ∈ x
  · have e : x ∆ {i} = x.erase i := by
      ext j
      rw [mem_symmDiff,mem_singleton,mem_erase]
      by_cases hj : j = i
      · subst j
        simp [hi]
      simp [hj]
    have := card_erase_add_one hi
    rw [e]
    omega
  · have e : x ∆ {i} = insert i x := by
      ext j
      rw [mem_symmDiff,mem_singleton,mem_insert]
      by_cases hj : j = i
      · subst j
        simp [hi]
      simp [hj]
    rw [e,card_insert_of_notMem hi]
    omega

/-- The external vertex boundary is the least common part by inclusion
for every specified set of private words. -/
theorem weakPatternCube : WeakPatternCube I := by
  intro t size M
  let C := weakCubeBoundary M
  let A := C ∪ M.filter fun x => x.card % 2 = 0
  let B := C ∪ M.filter fun x => ¬ x.card % 2 = 0
  have apart (x) (hx : x ∈ C) : x ∉ M := (mem_weakCubeBoundary.mp hx).2
  have diff : A ∆ B = M := by
    ext x
    have := apart x
    simp only [A,B,mem_symmDiff,mem_union,mem_filter]
    tauto
  have common : A ∩ B = C := by
    ext x
    simp only [A,B,mem_inter,mem_union,mem_filter]
    tauto
  have near (x) (hx : x ∈ M) (i : I) : x ∆ {i} ∈ C ∨ x ∆ {i} ∈ M := by
    by_cases h : x ∆ {i} ∈ M
    · exact .inr h
    exact .inl (mem_weakCubeBoundary.mpr ⟨⟨x,hx,i,rfl⟩,h⟩)
  constructor
  · refine ⟨A,B,(weakSetPattern_iff_neighbors size).mpr ⟨?_,?_⟩,diff,common⟩
    · intro x hx i
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      obtain ⟨m,even⟩ := mem_filter.mp
        ((mem_union.mp a).resolve_left (fun c => b (mem_union_left _ c)))
      exact mem_union.mpr ((near x m i).imp_right fun h =>
        mem_filter.mpr ⟨h,fun e => (flip_parity x i).mp e even⟩)
    · intro x hx i
      obtain ⟨b,a⟩ := mem_sdiff.mp hx
      obtain ⟨m,odd⟩ := mem_filter.mp
        ((mem_union.mp b).resolve_left (fun c => a (mem_union_left _ c)))
      exact mem_union.mpr ((near x m i).imp_right fun h =>
        mem_filter.mpr ⟨h,(flip_parity x i).mpr odd⟩)
  · rintro _ ⟨P,Q,same,rfl,rfl⟩ z hz
    obtain ⟨⟨x,hx,i,rfl⟩,out⟩ := mem_weakCubeBoundary.mp hz
    rw [mem_symmDiff] at out
    rw [mem_inter]
    rcases mem_symmDiff.mp hx with l | r
    · have hit := same.neighbor size (mem_sdiff.mpr l) i
      tauto
    · have hit := same.symm.neighbor size (mem_sdiff.mpr r) i
      tauto

end RankingsWithoutFrequencies.Foundations.Choice
