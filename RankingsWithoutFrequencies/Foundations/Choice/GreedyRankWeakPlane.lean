module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPlaneStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPlaneGrid
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMinimax
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Affine lines hiding a quadratic number of unit rankings -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem row_count {t q : ℕ} (ht : 2 ≤ t) (low : t ≤ q) (high : q < 2*t) :
    ∃ b : ℕ, 2 ≤ b ∧ b ≤ q ∧ t*t ≤ q*b ∧ q*b < t*t+2*t := by
  have qp : 0 < q := by omega
  have sq : 2*t ≤ t*t := Nat.mul_le_mul_right t ht
  let a := (t*t-1)/q
  have pos : 1 ≤ a := (Nat.le_div_iff_mul_le qp).mpr (by omega)
  have small : a < q := (Nat.div_lt_iff_lt_mul qp).mpr
    (lt_of_lt_of_le (by omega) (Nat.mul_le_mul low low))
  have large := (Nat.div_lt_iff_lt_mul qp).mp (show (t*t-1)/q < a+1 from Nat.lt_succ_self a)
  rw [mul_comm (a+1)] at large
  have tight : q*a ≤ t*t-1 := Nat.mul_div_le _ _
  refine ⟨a+1, by omega, by omega, by omega, ?_⟩
  rw [Nat.mul_succ]
  omega

/-- At width t ≥ 2 on at least t²+2t names there is a common family of
1+tq rankings, t ≤ q < 2t, simultaneously hiding at least t² rankings. -/
theorem weakHiddenRankPlane (t : ℕ) (ht : 2 ≤ t) (room : t*t+2*t ≤ Fintype.card V) :
    ∃ (q : ℕ) (Z U : Finset (Equiv.Perm V)), t ≤ q ∧ q < 2*t ∧
      Z.card = 1+t*q ∧ t*t ≤ U.card ∧ Disjoint Z U ∧ SameRankPatterns t (Z ∪ U) Z := by
  let d := Nat.clog 2 t
  let q := 2^d
  have pos : 0 < d := Nat.clog_pos Nat.one_lt_two ht
  have low : t ≤ q := Nat.le_pow_clog Nat.one_lt_two t
  have high : q < 2*t := by
    have lt := Nat.pow_pred_clog_lt_self 2 ht
    unfold q
    rw [← Nat.succ_pred_eq_of_pos pos, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left lt Nat.zero_lt_two
  obtain ⟨b, rows, fit, enough, cost⟩ := row_count ht low high
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite _
  have count : Fintype.card F = q := (Nat.card_eq_fintype_card (α := F)).symm.trans
    (GaloisField.card 2 d pos.ne')
  obtain ⟨u⟩ : Nonempty (Fin b ↪ F) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, count]; exact fit)
  obtain ⟨S,_,size⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset F).card by rw [card_univ, count]; exact low)
  obtain ⟨Z,U,z,uSize,away,h⟩ := RankSlope.hidden_grid u
    (by rw [Fintype.card_fin]; exact rows) S
  rw [size] at h
  have gridRoom : Fintype.card (F ×ₗ Fin b) < Fintype.card V := by
    rw [Fintype.card_lex, Fintype.card_prod, count, Fintype.card_fin]
    exact cost.trans_le room
  obtain ⟨C,D,c,e,dis,same⟩ := weakHiddenRankings gridRoom away h
  rw [size, count] at z
  rw [count, Fintype.card_fin] at uSize
  exact ⟨q,C,D,low,high,by rw [c,z,add_comm],by rw [e,uSize]; exact enough,dis,same⟩

private theorem plane_count {t q : ℕ} (ht : 2 ≤ t) (high : q < 2*t) :
    2*(1+t*q+t*t/2) ≤ 5*t*t ∧ 1+t*q+t*t/2 ≤ 5*(t*t/2) := by
  have prod : t*q + t ≤ 2*t*t := by
    nlinarith only [Nat.mul_le_mul_left t (show q+1 ≤ 2*t from high)]
  rw [mul_assoc 2] at prod
  have eq : 5*t*t = 5*(t*t) := mul_assoc _ _ _
  rw [eq]
  by_cases small : t = 2
  · subst t
    omega
  · omega

/-- A pair exchanging one fifth of its support, and a simultaneous
lower bound against all size-k estimates on the same family. -/
theorem greedyRankWeakPlane : GreedyRankWeakPlane V := by
  intro t ht room
  obtain ⟨q,Z,U,_,high,size,big,away,h⟩ := weakHiddenRankPlane t ht room
  let r := t*t/2
  let k := Z.card+r
  obtain ⟨A,B,same,a,b,common⟩ := SameWeakPatterns.hidden_partition h away
    (show r+r ≤ U.card by unfold r; omega)
  have count := plane_count ht high
  rw [← size] at count
  refine ⟨k, by unfold k; omega, count.1, count.2, ⟨A,B,?_,?_,same,a,b⟩, ?_⟩
  · have c := card_sdiff_add_card_inter A B
    rw [a, common, add_comm] at c
    exact c.symm
  · have c := card_sdiff_add_card_inter B A
    rw [b, inter_comm, common, add_comm] at c
    exact c.symm
  · intro n d plan
    obtain ⟨L,sub,len⟩ := exists_subset_card_eq (show 2*r ≤ U.card by unfold r; omega)
    have smaller := SameWeakPatterns.hidden_subsets h (Subset.rfl : Z ⊆ Z) sub (empty_subset U)
    rw [union_empty] at smaller
    exact smaller.hidden_loss (away.mono_right sub) rfl len plan

end RankingsWithoutFrequencies.Foundations.Choice
