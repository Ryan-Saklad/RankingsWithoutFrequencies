module

public import Mathlib.Analysis.SpecificLimits.Basic
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankEgyptianNumerics
import Mathlib.Tactic

@[expose] public section

/-! # Contraction of the normalized deficit for a rounded flow

At scale `y`, normalize the loss `U - F y` by a power of `y`.
At small scales the loss is at most `y * U`. At large scales the entire
flow is lost. Thus the normalized loss has a finite positive supremum.
An average over the reciprocal scales 2, 3, 7, 43, 1807 and a geometric
tail would contract that supremum strictly, which is impossible. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

private theorem deficit_geometric_tail (z : ℝ) (hz : 0 ≤ z) (hlt : z < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1)) (z / (1-z)) := by
  simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hz hlt).mul_left z

private theorem deficit_tail_sum (α U B : ℝ)
    (hr : (2 : ℝ) ^ α / 2 < 1) :
    HasSum (fun d : ℕ =>
        U / 3263442 * (1 / 2 : ℝ) ^ (d+1) -
        B * (3263442 ^ α / 3263442) * ((2:ℝ) ^ α / 2) ^ (d+1))
      (U / 3263442 - B * (3263442 ^ α / 3263442) *
        (((2:ℝ) ^ α / 2) / (1 - (2:ℝ) ^ α / 2))) := by
  have half := deficit_geometric_tail (1 / 2) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num] at half
  have h := half.mul_left (U / 3263442)
  rw [mul_one] at h
  exact h.sub ((deficit_geometric_tail _ (by positivity) hr).mul_left
    (B * (3263442 ^ α / 3263442)))

private theorem deficit_tail_term (α U B : ℝ) (n : ℕ) :
    U / 3263442 * (1 / 2 : ℝ) ^ n -
        B * (3263442 ^ α / 3263442) * ((2:ℝ) ^ α / 2) ^ n =
      (U - B * ((3263442:ℝ) * 2 ^ n) ^ α) / (3263442 * 2 ^ n) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3263442) (by positivity),
    div_pow, div_pow, one_pow, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem normalized_deficit_sup (α : ℝ) (ha : 0 ≤ α) (ha1 : α ≤ 1)
    (F : ℝ → ℝ) (U : ℝ) (hU : 0 < U)
    (hbnd : ∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U)
    (hvan : ∀ y : ℝ, U < y → F y = 0) :
    ∃ M : ℝ, 0 < M ∧
      (∀ h : ℝ, 0 < h → (U - F h) / h ^ α ≤ M) ∧
      (∀ b : ℝ, (∀ h : ℝ, 0 < h → (U - F h) / h ^ α ≤ b) → M ≤ b) := by
  let g (y : ℝ) := (U - F y) / y ^ α
  let S := g '' Set.Ioi (0 : ℝ)
  have hy0 : 0 < U + 1 := by positivity
  have hw : g (U + 1) ∈ S := ⟨U + 1, hy0, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨(U + 1) * U, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change 0 < y at hy
    refine (div_le_iff₀ (Real.rpow_pos_of_pos hy α)).2 ?_
    have hbase : U ≤ (U + 1) * U := by nlinarith [sq_nonneg U]
    have hlin : U - F y ≤ y * U := by linarith [(hbnd y hy).1]
    rcases le_total y 1 with hy1 | hy1
    · have hy2 : y ≤ y ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1
          ha1
      rw [mul_comm y U] at hlin
      exact hlin.trans (mul_le_mul hbase hy2 hy.le (by positivity))
    · have hone := Real.one_le_rpow hy1 ha
      apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ (U+1)*U) hone)
      rcases le_or_gt y U with h | h
      · exact hlin.trans (mul_le_mul_of_nonneg_right (by linarith : y ≤ U+1) hU.le)
      · rw [hvan y h, sub_zero]
        exact hbase
  refine ⟨sSup S, ?_, fun y hy => le_csSup hbd ⟨y, hy, rfl⟩, ?_⟩
  · apply lt_of_lt_of_le _ (le_csSup hbd hw)
    dsimp [g]
    rw [hvan _ (by linarith), sub_zero]
    positivity
  · intro b hb
    refine csSup_le ⟨_, hw⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hb y hy

/-- Reciprocal scales contract the largest normalized deficit whenever their
power moment, including the geometric remainder, has enough slack to absorb
the relative cost `η` of the chosen paths. The choice of paths may depend on
a uniform bound for the normalized deficit. -/
theorem greedyRankReciprocalDeficit (α β η : ℝ) (ha : 0 ≤ α) (ha1 : α ≤ 1) (hb : 1 ≤ β)
    (hr : (2 : ℝ) ^ α / 2 < 1)
    (hcoeff :
      β * (1 / β) ^ α + (β - 1) * ((2 : ℝ) ^ α / 2 + (3 : ℝ) ^ α / 3 +
      (7 : ℝ) ^ α / 7 + (43 : ℝ) ^ α / 43 + (1807 : ℝ) ^ α / 1807 +
      ((3263442 : ℝ) ^ α / 3263442) * (((2 : ℝ) ^ α / 2) / (1 - (2 : ℝ) ^ α / 2))) <
      (2 * β - 1) * (1 - η))
    (F : ℝ → ℝ) (U : ℝ) (hU : 0 < U)
    (hbnd : ∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U)
    (hvan : ∀ y : ℝ, U < y → F y = 0)
    (hstep : ∀ M : ℝ, 0 < M → ∀ h : ℝ, 0 < h →
      U - F h ≤ M * h ^ α →
      (∀ w : ℝ, 0 < w → U - F (w*h) ≤ M * h ^ α * w ^ α) →
      ∀ N : ℕ, β * F (h / β) + (β - 1) * (F (2*h)/2 + F (3*h)/3 + F (7*h)/7 + F (43*h)/43 +
        F (1807*h)/1807 + ∑ d ∈ range N, F (3263442 * 2 ^ (d+1) * h) / (3263442 * 2 ^ (d+1))) ≤
        (2 * β - 1) * (F h + η * (M * h ^ α))) : False := by
  obtain ⟨M, hM, hupper, hleast⟩ := normalized_deficit_sup α ha ha1 F U hU hbnd hvan
  have hb0 : 0 < β := by linarith only [hb]
  have hp : 0 < 2 * β - 1 := by linarith only [hb]
  let C : ℝ := β * (1 / β) ^ α + (β - 1) * ((2 : ℝ) ^ α / 2 + (3 : ℝ) ^ α / 3 +
    (7 : ℝ) ^ α / 7 + (43 : ℝ) ^ α / 43 + (1807 : ℝ) ^ α / 1807 +
    ((3263442 : ℝ) ^ α / 3263442) * (((2 : ℝ) ^ α / 2) / (1 - (2 : ℝ) ^ α / 2)))
  have hC : (C + (2 * β - 1) * η) * M / (2 * β - 1) < M := by
    rw [div_lt_iff₀ hp, mul_comm M]
    apply mul_lt_mul_of_pos_right _ hM
    dsimp [C]
    linarith only [hcoeff]
  refine (not_le_of_gt hC) (hleast _ ?_)
  intro h hh
  let B := M * h ^ α
  have hs (w : ℝ) (hw : 0 < w) : U - F (w*h) ≤ B * w ^ α := by
    have hi := (div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hw hh) _)).mp
      (hupper (w*h) (mul_pos hw hh))
    rw [Real.mul_rpow hw.le hh.le, mul_comm (w ^ α), ← mul_assoc] at hi
    exact hi
  have hself := (div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mp (hupper h hh)
  have hs' (w : ℝ) (hw : 0 < w) : (U - B * w ^ α) / w ≤ F (w*h) / w :=
    div_le_div_of_nonneg_right (sub_le_comm.mp (hs w hw)) hw.le
  have small := sub_le_comm.mp (hs (1/β) (by positivity))
  rw [show 1 / β * h = h / β by ring] at small
  have hlim : β * (U - B * (1 / β) ^ α) + (β - 1) *
      ((U - B * 2 ^ α) / 2 + (U - B * 3 ^ α) / 3 + (U - B * 7 ^ α) / 7 +
       (U - B * 43 ^ α) / 43 + (U - B * 1807 ^ α) / 1807 +
       (U / 3263442 - B * (3263442 ^ α / 3263442) *
       (((2:ℝ) ^ α / 2) / (1 - (2:ℝ) ^ α / 2)))) ≤
      (2 * β - 1) * (F h + η * B) := by
    apply le_of_tendsto' (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.add (deficit_tail_sum α U B hr).tendsto_sum_nat)))
    intro N
    simp only [deficit_tail_term]
    refine le_trans ?_ (hstep M hM h hh hself hs N)
    refine add_le_add (mul_le_mul_of_nonneg_left small hb0.le)
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hb))
    refine add_le_add ?_ (sum_le_sum fun d _ => hs' _ (by positivity))
    exact add_le_add (add_le_add (add_le_add (add_le_add (hs' 2 (by norm_num))
      (hs' 3 (by norm_num))) (hs' 7 (by norm_num))) (hs' 43 (by norm_num)))
      (hs' 1807 (by norm_num))
  have hineq : (2 * β - 1) * (U - F h) ≤ (C + (2 * β - 1) * η) * B := by
    dsimp [C]
    linarith only [hlim]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hh _), div_mul_eq_mul_div,
    le_div_iff₀ hp, mul_comm (U - F h), mul_assoc _ M]
  exact hineq

/-- A positive optimum with linearly vanishing rounding error at small scales
and zero rounded flow at large scales cannot satisfy all of the stage bounds. -/
theorem greedyRankEgyptianDeficit (F : ℝ → ℝ) (U : ℝ) (hU : 0 < U)
    (hbnd : ∀ y : ℝ, 0 < y → (1 - y) * U ≤ F y ∧ F y ≤ U)
    (hvan : ∀ y : ℝ, U < y → F y = 0)
    (hstep : ∀ h : ℝ, 0 < h → ∀ N : ℕ,
      6 * F (h / 6) + 5 * (F (2*h)/2 + F (3*h)/3 + F (7*h)/7 + F (43*h)/43 +
      F (1807*h)/1807 + ∑ d ∈ range N, F (3263442 * 2 ^ (d+1) * h) / (3263442 * 2 ^ (d+1))) ≤
      11 * ((6 / 121) * U + (1 - 6 / 121) * F h)) : False := by
  refine greedyRankReciprocalDeficit (1 / 5) 6 (6 / 121) (by norm_num) (by norm_num)
    (by norm_num) greedyRankEgyptianRatio ?_ F U hU hbnd hvan ?_
  · rw [show (6 : ℝ) - 1 = 5 by norm_num, show (2:ℝ)*6 - 1 = 11 by norm_num]
    exact greedyRankEgyptianCoefficient
  intro M _ h hh hself _ N
  rw [show (6 : ℝ) - 1 = 5 by norm_num, show (2:ℝ)*6 - 1 = 11 by norm_num]
  exact (hstep h hh N).trans (by linarith only [hself])

end RankingsWithoutFrequencies.Foundations.Choice
