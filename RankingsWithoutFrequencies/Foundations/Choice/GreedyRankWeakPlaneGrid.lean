module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakUnits
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeGrid
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Hidden words from parallel classes in a finite plane

Kautz and Singleton, *Nonrandom binary superimposed codes*, §V-B,
use degree-one functions for two information digits. Here their graphs
on any subset of at least two rows, together with the zero word, hide
all unit words at width equal to the number of chosen slopes.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

namespace RankSlope

variable {F B : Type*} [Field F] (u : B ↪ F)

/-- Two distinct points on a line of slope x determine x as a quotient. -/
theorem intercept_slope {a b : F ×ₗ B} (ne : a ≠ b) {x : F}
    (same : intercept u x a = intercept u x b) :
    ((ofLex a).1 - (ofLex b).1) / (u (ofLex a).2 - u (ofLex b).2) = x := by
  unfold intercept at same
  have nz : u (ofLex a).2 - u (ofLex b).2 ≠ 0 := by
    intro zero
    have row := u.injective (sub_eq_zero.mp zero)
    rw [row] at same
    exact ne (ofLex.injective (Prod.ext (sub_left_inj.mp same) row))
  apply (div_eq_iff nz).mpr
  linear_combination same

variable [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]

include u in
/-- On the grid F × B with at least two rows, the zero word and the
graphs for all intercepts at slopes in S hide every unit word from
sets of at most |S| coordinates. -/
theorem hidden_grid (rows : 2 ≤ Fintype.card B) (S : Finset F) :
    ∃ Z U : Finset (Finset (F ×ₗ B)), Z.card = S.card * Fintype.card F + 1 ∧
      U.card = Fintype.card F * Fintype.card B ∧ Disjoint Z U ∧
      SameWeakPatterns weakSetBit S.card (Z ∪ U) Z := by
  let P := F ×ₗ B
  let line (z : F × F) : Finset P := univ.filter fun p => intercept u z.1 p = z.2
  have mem (z : F × F) (p : P) : p ∈ line z ↔ intercept u z.1 p = z.2 := by simp [line]
  have two (z : F × F) : 1 < (line z).card := by
    obtain ⟨i,_,j,_,ne⟩ := one_lt_card.mp
      (show 1 < (univ : Finset B).card by rw [card_univ]; exact rows)
    let point (v : B) : P := toLex (z.2 + u v * z.1, v)
    have hit (v : B) : point v ∈ line z := (mem z _).mpr (by simp [point,intercept])
    exact one_lt_card.mpr ⟨point i, hit i, point j, hit j, fun eq =>
      ne (congrArg (fun p : P => (ofLex p).2) eq)⟩
  have inj : Function.Injective line := by
    intro z z' eq
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (two z)
    have a' := (mem z' a).mp (eq ▸ ha)
    have b' := (mem z' b).mp (eq ▸ hb)
    have a₀ := (mem z a).mp ha
    have b₀ := (mem z b).mp hb
    have slope := (intercept_slope u ne (a₀.trans b₀.symm)).symm.trans
      (intercept_slope u ne (a'.trans b'.symm))
    exact Prod.ext slope (a₀.symm.trans ((congrArg (fun x => intercept u x a) slope).trans a'))
  let L := (S ×ˢ (univ : Finset F)).image line
  let U := (univ : Finset P).image fun p => ({p} : Finset P)
  have big (x : Finset P) (hx : x ∈ L) : 1 < x.card := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact two z
  have nz : ∅ ∉ L := fun hx => by simpa using big ∅ hx
  refine ⟨insert ∅ L, U, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem nz]
    unfold L
    rw [card_image_of_injective _ inj, card_product, card_univ]
  · unfold U
    rw [card_image_of_injective _ Finset.singleton_injective, card_univ,
      Fintype.card_lex, Fintype.card_prod]
  · refine disjoint_left.mpr ?_
    intro x hx hu
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    rcases mem_insert.mp hx with eq | h
    · simp at eq
    · simpa using big {p} h
  · intro J hj f
    constructor
    · rintro ⟨x, hx, fit⟩
      rcases mem_union.mp hx with hz | hu
      · exact ⟨x, hz, fit⟩
      obtain ⟨p,_,rfl⟩ := mem_image.mp hu
      by_cases hp : p ∈ J
      · let slope (a : P) := ((ofLex a).1 - (ofLex p).1) / (u (ofLex a).2 - u (ofLex p).2)
        obtain ⟨s,hs,avoid⟩ := exists_mem_notMem_of_card_lt_card
          (show ((J.erase p).image slope).card < S.card from
            card_image_le.trans_lt ((card_erase_lt_of_mem hp).trans_le hj))
        let z := (s,intercept u s p)
        have hz : line z ∈ L := mem_image_of_mem _ (mem_product.mpr ⟨hs,mem_univ _⟩)
        refine ⟨line z, mem_insert_of_mem hz, fun a ha => ?_⟩
        rw [← fit a ha, weakSetBit, weakSetBit, decide_eq_decide, mem, mem_singleton]
        constructor
        · intro same
          by_contra ne
          exact avoid (mem_image.mpr ⟨a,mem_erase.mpr ⟨ne,ha⟩,intercept_slope u ne same⟩)
        · rintro rfl
          rfl
      · refine ⟨∅,mem_insert_self _ _,fun a ha => ?_⟩
        have ne : a ≠ p := fun e => hp (e ▸ ha)
        rw [← fit a ha]
        simp [weakSetBit,ne]
    · rintro ⟨x,hx,fit⟩
      exact ⟨x,mem_union_left _ hx,fit⟩

end RankSlope

end RankingsWithoutFrequencies.Foundations.Choice
