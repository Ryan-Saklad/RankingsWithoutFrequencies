module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakMostBatches
import Mathlib.Tactic

@[expose] public section

/-! # A uniform bound up to (1/2−ε)t²

At populations above t²/4 take b = floor(εt/2). A batch then costs
at most 2k queries, and a factor ceil(2/ε) in the number of rounds
suffices. Below the quarter threshold use the fixed 12k estimate.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V] {t k n b r : ℕ}

/-- A feasible integer batch width with an explicit lower bound.
The threshold εt ≥ 2 makes floor(εt/2) positive. -/
theorem WeakJoin.extension_parameters (ε : ℝ) (pos : 0 < ε) (small : ε < 1/4)
    (large : 2 ≤ ε*t) (size : (k : ℝ) ≤ (1/2-ε)*t*t) :
    let b := ⌊ε*t/2⌋₊
    4 ≤ t ∧ 1 ≤ b ∧ b ≤ t-2 ∧ k ≤ (t-b).choose 2 + 2 ∧
      t ≤ 2*b*⌈2/ε⌉₊ ∧ 12 ≤ 2*⌈2/ε⌉₊ := by
  intro b
  have tn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have big : 8 ≤ (t : ℝ) := by nlinarith only [large,small,tn]
  have ht : 8 ≤ t := by exact_mod_cast big
  have lower : 1 ≤ (b : ℝ) := by
    exact_mod_cast (show 1 ≤ b from Nat.floor_pos.mpr (by linarith))
  have upper : (b : ℝ) ≤ ε*t/2 := Nat.floor_le (by linarith)
  have floor : ε*t/2 < (b : ℝ)+1 := Nat.lt_floor_add_one _
  have bt : b+2 ≤ t := by
    have bd : (b : ℝ)+2 ≤ t := by nlinarith only [upper,big,small,tn]
    exact_mod_cast bd
  have mult : 2 ≤ (⌈2/ε⌉₊ : ℝ)*ε := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have rib : t ≤ 2*b*⌈2/ε⌉₊ := by
    suffices (t : ℝ) ≤ 2*b*⌈2/ε⌉₊ by exact_mod_cast this
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [floor,lower,mul_le_mul_of_nonneg_left mult (Nat.cast_nonneg b)]
  have coeff : 6 ≤ (⌈2/ε⌉₊ : ℝ) := by
    nlinarith only [mult,small,Nat.cast_nonneg (α := ℝ) ⌈2/ε⌉₊]
  have six : 6 ≤ ⌈2/ε⌉₊ := by exact_mod_cast coeff
  refine ⟨by omega,by exact_mod_cast lower,by omega,?_,rib,by omega⟩
  have quad : 2*k ≤ (t-b)*(t-b-1) := by
    suffices (2 : ℝ)*k ≤ ((t-b : ℕ) : ℝ)*((t-b-1 : ℕ) : ℝ) by exact_mod_cast this
    rw [Nat.cast_sub (by omega : 1 ≤ t-b), Nat.cast_sub (by omega : b ≤ t), Nat.cast_one]
    nlinarith only [size,lower,tn,sq_nonneg (b : ℝ),
      mul_le_mul_of_nonneg_right upper tn,mul_le_mul_of_nonneg_right large tn]
  rw [← Nat.two_mul_choose_two] at quad
  omega

private theorem extension_rounds (hb : 1 ≤ b) (ht : 4 ≤ t) (fit : t ≤ 2*b*r) :
    n.choose 2 ⌈/⌉ b ≤ r*((n*n) ⌈/⌉ t) := by
  apply (ceilDiv_le_iff_le_mul hb).mpr
  have nt : n*n ≤ t*((n*n) ⌈/⌉ t) := (ceilDiv_le_iff_le_mul (show 0 < t by omega)).mp le_rfl
  nlinarith only [Nat.two_mul_choose_two n,Nat.mul_le_mul_left n (Nat.sub_le n 1),
    nt,Nat.mul_le_mul_right ((n*n) ⌈/⌉ t) fit]

private theorem extension_cost (ht : 4 ≤ t) (bt : b ≤ t-2) (large : t*t ≤ 4*k) :
    k + (b+1)*(t-b-2) ≤ 2*k := by
  let j := t-b-2
  have e : b+1+j+1 = t := by unfold j; omega
  have bound : 4*((b+1)*j) ≤ t*t := by
    rw [← e]
    rcases Nat.le_total j (b+1) with le | le
    · obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le le
      rw [h]
      nlinarith [Nat.zero_le (a*a)]
    · obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le le
      rw [h]
      nlinarith [Nat.zero_le (a*a)]
  unfold j at bound
  omega

/-- An explicit threshold and constant for the extension of partial
ranking recovery to all k ≤ (1/2−ε)t². -/
theorem greedyRankWeakMostExtension : GreedyRankWeakMostExtension V := by
  dsimp only [GreedyRankWeakMostExtension]
  intro ε pos small t k d large hk size
  obtain ⟨ht,hb,bt,fit,rib,coeff⟩ := extension_parameters ε pos small large size
  by_cases low : 4*k ≤ t*t
  · obtain ⟨lower,upper⟩ := greedyRankWeakMost (V := V) t k d (by omega) hk low
    exact ⟨lower,fun goal => relax (upper goal)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k coeff))⟩
  obtain ⟨lower,upper⟩ := greedyRankWeakMostBatches (V := V) t _ k d ht hb bt hk fit
  refine ⟨lower, fun goal => relax (upper goal) ?_⟩
  have batch := extension_cost ht bt (show t*t ≤ 4*k by omega)
  exact (Nat.mul_le_mul batch (extension_rounds hb ht rib)).trans_eq (by ring)

end RankingsWithoutFrequencies.Foundations.Choice
