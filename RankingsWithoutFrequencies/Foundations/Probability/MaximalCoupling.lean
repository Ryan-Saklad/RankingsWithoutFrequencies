module

public import RankingsWithoutFrequencies.Foundations.Probability.Coupling

/-! # The finite coupling inequality and maximal couplings

Finite nonnegative weights of equal total mass admit a coupling. On a common
alphabet, the least off-diagonal mass is their total variation, attained by
putting the common part on the diagonal.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Probability

open RankingsWithoutFrequencies.Foundations.Probability (IsCoupling disagreement disagreement_eq totalVariation totalVariation_eq)

section Existence

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem weight_le_total {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (i : X) :
    p i ≤ ∑ j, p j := Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)

/-- Equal finite nonnegative masses can always be coupled by normalized outer product;
the zero-total case yields the zero table. -/
theorem exists_coupling {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ y, 0 ≤ q y) (mass : ∑ x, p x = ∑ y, q y) :
    ∃ J, IsCoupling p q J := by
  by_cases hz : ∑ x, p x = 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
    · intro x; simp only [Finset.sum_const_zero]
      exact le_antisymm (hp x) (hz ▸ weight_le_total hp x)
    · intro y; simp only [Finset.sum_const_zero]
      exact le_antisymm (hq y) ((mass.symm.trans hz) ▸ weight_le_total hq y)
  refine ⟨fun x y => p x * q y / (∑ i, p i),
    fun x y => div_nonneg (mul_nonneg (hp x) (hq y)) (Finset.sum_nonneg fun i _ => hp i), ?_, ?_⟩
  · intro x; rw [← Finset.sum_div, ← Finset.mul_sum, ← mass, mul_div_cancel_right₀ _ hz]
  · intro y; rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ hz]

end Existence

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- A coupling's off-diagonal mass is bounded below by the total variation
between its outcome marginals. -/
theorem disagreement_ge_tv {p q : Y → ℝ} {J : Y → Y → ℝ} (hJ : IsCoupling p q J) :
    totalVariation p q ≤ disagreement J := by
  have mass : ∑ i, p i = ∑ i, q i := by
    simp only [← hJ.row, ← hJ.col]
    exact Finset.sum_comm
  rw [disagreement_eq hJ, totalVariation_eq mass]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  apply le_min
  · rw [← hJ.row]; exact Finset.single_le_sum (fun j _ => hJ.nonneg i j) (Finset.mem_univ i)
  · rw [← hJ.col]; exact Finset.single_le_sum (fun j _ => hJ.nonneg j i) (Finset.mem_univ i)

/-- Place the common part on the diagonal; the two residual marginals have
disjoint supports, so every coupling of the residuals attains the TV floor.
The proof allows arbitrary equal finite total mass, including zero. -/
theorem maximal_coupling {p q : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (mass : ∑ i, p i = ∑ i, q i) :
    ∃ J, IsCoupling p q J ∧ (∀ i, J i i = min (p i) (q i)) ∧ disagreement J = totalVariation p q := by
  let d := fun i => min (p i) (q i)
  have balance : ∑ i, (p i - d i) = ∑ i, (q i - d i) := by simp [Finset.sum_sub_distrib, mass]
  obtain ⟨K, hK⟩ := exists_coupling (fun i => sub_nonneg.mpr (min_le_left (p i) (q i)))
    (fun i => sub_nonneg.mpr (min_le_right (p i) (q i))) balance
  have diag (i : Y) : K i i = 0 := by
    apply le_antisymm _ (hK.nonneg i i)
    by_cases h : p i ≤ q i
    · have bound := Finset.single_le_sum (f := K i) (fun j _ => hK.nonneg i j) (Finset.mem_univ i)
      simpa [hK.row, min_eq_left h] using bound
    · have bound := Finset.single_le_sum (f := fun j => K j i) (fun j _ => hK.nonneg j i) (Finset.mem_univ i)
      simpa [hK.col, min_eq_right (le_of_not_ge h)] using bound
  let J := fun i j => K i j + if i = j then d i else 0
  have hJ : IsCoupling p q J := by
    refine ⟨fun i j => add_nonneg (hK.nonneg i j) ?_, ?_, ?_⟩
    · split <;> simp_all [d]
    · intro i; simp [J, Finset.sum_add_distrib, hK.row, d]
    · intro j; simp [J, Finset.sum_add_distrib, hK.col, d]
  have exactDiag (i : Y) : J i i = d i := by simp [J, diag]
  exact ⟨J, hJ, exactDiag, by simp only [disagreement_eq hJ, exactDiag, totalVariation_eq mass, d]⟩

/-- Equality in the coupling inequality is equivalent to saturating the
common mass on every diagonal cell. -/
theorem disagreement_eq_tv_iff {p q : Y → ℝ} {J : Y → Y → ℝ} (hJ : IsCoupling p q J) :
    disagreement J = totalVariation p q ↔ ∀ i, J i i = min (p i) (q i) := by
  have mass : ∑ i, p i = ∑ i, q i := by simp only [← hJ.row, ← hJ.col]; exact Finset.sum_comm
  have bound (i : Y) : J i i ≤ min (p i) (q i) := by
    apply le_min
    · rw [← hJ.row]; exact Finset.single_le_sum (fun j _ => hJ.nonneg i j) (Finset.mem_univ i)
    · rw [← hJ.col]; exact Finset.single_le_sum (fun j _ => hJ.nonneg j i) (Finset.mem_univ i)
  simp only [disagreement_eq hJ, totalVariation_eq mass, sub_right_inj]
  simpa using Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => bound i)

end RankingsWithoutFrequencies.Foundations.Probability
