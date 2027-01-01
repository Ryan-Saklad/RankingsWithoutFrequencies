module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section

/-! # Width and cost of a prefix batch for partial recovery -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

variable {t k a b : ℕ}

/-- For m twice the rounded ratio of population size to query width,
the marked-word isolation threshold permits a whole eighth of the width
to be reserved for new coordinates. -/
private theorem most_isolation (ht : 2 ≤ t) (size : 4*k ≤ t*t)
    (ha : 0 < a) (ak : k ≤ t*a) (aq : 4*a ≤ t+3)
    (hb : b = (t+7)/8) (bt : b ≤ t) :
    k + 2*(2*a-1) + (2*a).choose 2 ≤ 2*a*(t-b+1) := by
  have fit : k+a+2*a*a ≤ 2*a*(t-b)+2 := by
    by_cases room : 2*b+2*a+1 ≤ t
    · have h := Nat.mul_le_mul_left a room
      have e : t-b+b=t := Nat.sub_add_cancel bt
      nlinarith only [h,ak,congrArg (fun n => 2*a*n) e]
    · have small : t ≤ 13 := by omega
      have bound : a ≤ 4 := by omega
      interval_cases a <;> interval_cases t <;> omega
  have twice : 2*a-1+1 = 2*a := by omega
  have bin : (2*a).choose 2 = a*(2*a-1) := by
    rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [bin]
  nlinarith only [fit,twice,congrArg (fun n => a*n) twice]

/-- Batches of size ceil(t/8) have a choice of isolation count m such that
the previous optional list fits, at most t words remain unresolved and
the cost including the new optional reserve is at most twice k. -/
theorem most_parameters_two (ht : 2 ≤ t) (hk : 1 ≤ k) (size : 4*k ≤ t*t) :
    let b := t ⌈/⌉ 8
    b ≤ t ∧ ∃ m : ℕ, 0 < m ∧ m-1 ≤ t ∧
      k + 2*(m-1) + m.choose 2 ≤ m*(t-b+1) ∧ k+(m-1)+b*(m-1) ≤ 2*k := by
  let b := t ⌈/⌉ 8
  have hb : b = (t+7)/8 := by unfold b; rw [Nat.ceilDiv_eq_add_pred_div]; omega
  have bt : b ≤ t := by omega
  refine ⟨bt, ?_⟩
  by_cases narrow : 2*k ≤ t
  · refine ⟨1, by decide, by omega, ?_, ?_⟩
    · change k+2*(1-1)+Nat.choose 1 2 ≤ 1*(t-b+1)
      norm_num
      omega
    · simp; omega
  let a := k ⌈/⌉ t
  have pos : 0 < t := by omega
  have ak : k ≤ t*a := (ceilDiv_le_iff_le_mul pos).mp le_rfl
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, Nat.mul_zero] at ak
    omega
  have prev : t*(a-1) < k := by
    by_contra! h
    have : a ≤ a-1 := (ceilDiv_le_iff_le_mul pos).mpr h
    omega
  have dec : t*(a-1)+t=t*a := by
    rw [← Nat.mul_succ, show (a-1).succ = a by omega]
  have aq : 4*a ≤ t+3 := by
    by_contra! h
    nlinarith only [dec,size,prev,Nat.mul_le_mul_left t h]
  refine ⟨2*a, by omega, by omega, most_isolation ht size ha ak aq hb bt, ?_⟩
  change k+(2*a-1)+b*(2*a-1) ≤ 2*k
  have cost : (b+1)*(2*a-1) ≤ k := by
    by_cases one : a = 1
    · norm_num [one]
      omega
    by_cases large : 9 ≤ t
    · calc (b+1)*(2*a-1) ≤ (b+1)*(3*(a-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3*(b+1)*(a-1) := by ring
        _ ≤ t*(a-1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ k := prev.le
    · have two : a = 2 := by omega
      norm_num [two, show b = 1 by omega] at prev ⊢
      omega
  rw [Nat.add_mul, Nat.one_mul] at cost
  omega

/-- The same parameters also meet a three-query allowance per member. -/
theorem most_parameters (ht : 2 ≤ t) (hk : 1 ≤ k) (size : 4*k ≤ t*t) :
    let b := t ⌈/⌉ 8
    b ≤ t ∧ ∃ m : ℕ, 0 < m ∧ m-1 ≤ t ∧
      k + 2*(m-1) + m.choose 2 ≤ m*(t-b+1) ∧ k+(m-1)+b*(m-1) ≤ 3*k := by
  obtain ⟨bt,m,hm,mt,fit,cost⟩ := most_parameters_two ht hk size
  exact ⟨bt,m,hm,mt,fit,cost.trans (by omega)⟩

end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
