module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPlaneScaleStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPlane
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Padding the affine-plane obstruction to arbitrary large sizes -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

private theorem padding_room {n k r : ℕ} (large : 160 ≤ k) (fit : k ≤ 2*n)
    (small : r ≤ k) : k+r ≤ Nat.factorial n := by
  have big : 80 ≤ n := by omega
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
  rw [eq,Nat.add_comm 5 m]
  change k+r ≤ Nat.factorial (m+4+1)
  rw [Nat.factorial_succ]
  have enough : 4 ≤ Nat.factorial (m+4) :=
    le_trans (by decide : 4 ≤ Nat.factorial 4) (Nat.factorial_le (by omega))
  exact (show k+r ≤ (m+4+1)*4 by omega).trans (Nat.mul_le_mul_left _ enough)

/-- The obstruction holds for every sufficiently large support size and
all smaller query widths, with an explicit square-root additive term. -/
theorem greedyRankWeakPlaneScale {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakPlaneScale V := by
  intro k v q d large fit t narrow plan
  have ht : 8 ≤ t := Nat.le_sqrt.mpr (by omega)
  have sq : t*t ≤ 2*k/5 := Nat.sqrt_le _
  have next : 2*k/5 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have room : t*t+2*t ≤ Fintype.card V := by
    have := Nat.mul_le_mul_right t ht
    omega
  obtain ⟨p,Z,U,_,high,size,big,away,h⟩ := weakHiddenRankPlane t (by omega) room
  let r := t*t/2
  obtain ⟨L,sub,len⟩ := exists_subset_card_eq (show 2*r ≤ U.card by unfold r; omega)
  have hidden := SameWeakPatterns.hidden_subsets h (Subset.rfl : Z ⊆ Z) sub (empty_subset U)
  rw [union_empty] at hidden
  have cost : Z.card+r ≤ k := by
    have bound : t*p + t ≤ 2*(t*t) := by
      nlinarith only [Nat.mul_le_mul_left t (show p+1 ≤ 2*t from high)]
    unfold r
    omega
  have enough : k+r ≤ Fintype.card (Equiv.Perm V) := by
    rw [Fintype.card_perm]
    exact padding_room large fit (by omega)
  obtain ⟨C,c,dis,same⟩ := hidden.pad_hidden (away.mono_right sub) len cost enough
  have thin : SameWeakPatterns rankComparisonBit v (C ∪ L) C :=
    fun S hS => same S (hS.trans narrow)
  have loss := thin.hidden_loss dis c len plan
  refine ⟨loss, ?_⟩
  have high' : (t+1)*(t+1) = t*t+2*t+1 := by ring
  unfold r at loss
  omega

end RankingsWithoutFrequencies.Foundations.Choice
