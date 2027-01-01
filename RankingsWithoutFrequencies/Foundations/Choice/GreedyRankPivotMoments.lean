module

public import RankingsWithoutFrequencies.Foundations.Decision.CovarianceAlgebra
public import RankingsWithoutFrequencies.Foundations.Probability.ProductUpdate
public import RankingsWithoutFrequencies.Foundations.Probability.TotalVariationTests

@[expose] public section

/-! # Blocks missed by independent pivots

The bit at each name records omission from the pivot set. The moments hold at
different omission probabilities, including zero or one for already decided
names. All independence used within a sum comes from disjointness of blocks.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.PivotSelection

open Finset
open RankingsWithoutFrequencies.Foundations.Decision
open RankingsWithoutFrequencies.Foundations.Probability

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Select the names with omission bit false. -/
def names (x : α → Bool) : Finset α := univ.filter (fun a => x a = false)

/-- The indicator of a block having no pivot. -/
noncomputable def miss (A : Finset α) (x : α → Bool) : ℝ :=
  if ∀ a ∈ A, x a = true then 1 else 0

/-- Number of missed blocks, as a real-valued statistic. -/
noncomputable def misses (B : Finset (Finset α)) (x : α → Bool) : ℝ :=
  ∑ A ∈ B, miss A x

theorem misses_eq_card (B : Finset (Finset α)) (x : α → Bool) :
    misses B x = ((B.filter fun A => Disjoint A (names x)).card : ℝ) := by
  have h (A : Finset α) : (∀ a ∈ A, x a = true) ↔ Disjoint A (names x) := by
    simp [Finset.disjoint_left, names]
  simp only [misses, miss, h, sum_boole]

variable {d : α → ℝ} (hd : ∀ a, 0 ≤ d a ∧ d a ≤ 1)
include hd

theorem expectation_miss (A : Finset α) :
    expectation (tensor fun a => bernoulliVec (d a)) (miss A) = ∏ a ∈ A, d a := by
  unfold miss
  rw [expectation_ite_one_zero]
  exact eventMass_bernoulli_all_true hd A

theorem expectation_misses (B : Finset (Finset α)) :
    expectation (tensor fun a => bernoulliVec (d a)) (misses B) =
      ∑ A ∈ B, ∏ a ∈ A, d a := by
  unfold misses
  rw [expectation_sum]
  exact sum_congr rfl fun A _ => expectation_miss hd A

theorem expectation_names :
    expectation (tensor fun a => bernoulliVec (d a)) (fun x => ((names x).card : ℝ)) =
      ∑ a, (1-d a) := by
  have he : (fun x : α → Bool => ((names x).card : ℝ)) =
      fun x => ∑ a, (1 - miss {a} x) := by
    funext x
    have eq (a : α) : (1 : ℝ) - miss {a} x = if x a = false then 1 else 0 := by
      cases h : x a <;> simp [miss, h]
    simp only [eq, sum_boole, names]
  have hw := isProbVec_tensor fun a => isProbVec_bernoulliVec (hd a).1 (hd a).2
  rw [he, expectation_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [expectation_sub, expectation_const_of_sum hw.sum_eq_one, expectation_miss hd,
    prod_singleton]

/-- Two misses occur together precisely when every name in the union is omitted. -/
theorem covariance_miss (A C : Finset α) :
    covariance (tensor fun a => bernoulliVec (d a)) (miss A) (miss C) =
      (∏ a ∈ A ∪ C, d a) - (∏ a ∈ A, d a) * ∏ a ∈ C, d a := by
  have hw := isProbVec_tensor fun a => isProbVec_bernoulliVec (hd a).1 (hd a).2
  have he : (fun x => miss A x * miss C x) = miss (A ∪ C) := by
    funext x
    simp only [miss, Finset.forall_mem_union]
    split <;> split <;> simp_all
  rw [covariance_eq_sub hw.sum_eq_one, he, expectation_miss hd, expectation_miss hd,
    expectation_miss hd]

/-- Exact variance of the missed count for any disjoint block family. -/
theorem variance_misses {B : Finset (Finset α)} (hB : (B : Set (Finset α)).PairwiseDisjoint id) :
    variance (tensor fun a => bernoulliVec (d a)) (misses B) =
      ∑ A ∈ B, ((∏ a ∈ A, d a) - (∏ a ∈ A, d a)^2) := by
  unfold misses
  rw [← covariance_self, covariance_sum_left]
  refine sum_congr rfl fun A hA => ?_
  rw [covariance_sum_right, sum_eq_single_of_mem A hA]
  · rw [covariance_miss hd, union_self, sq]
  · intro C hC hne
    rw [covariance_miss hd, prod_union (show Disjoint A C from hB hA hC hne.symm), sub_self]

theorem variance_misses_le {B : Finset (Finset α)}
    (hB : (B : Set (Finset α)).PairwiseDisjoint id) :
    variance (tensor fun a => bernoulliVec (d a)) (misses B) ≤
      expectation (tensor fun a => bernoulliVec (d a)) (misses B) := by
  rw [variance_misses hd hB, expectation_misses hd]
  exact sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)

end RankingsWithoutFrequencies.Foundations.Choice.PivotSelection
