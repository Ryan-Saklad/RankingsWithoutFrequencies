module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotDecay
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotMoments

@[expose] public section

/-! # A squared penalty for each word and scale

A block family of length `m` contributes the squared deviation of its missed
count multiplied by `m^6`. A bound on this single penalty yields the desired
count at its scale. All score estimates are unnormalized, including when the
ground set is empty.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.PivotSelection

open Finset
open RankingsWithoutFrequencies.Foundations.Decision
open RankingsWithoutFrequencies.Foundations.Probability

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Squared deviation from the initial mean at pivot rate `1/b`, scaled
by the sixth power of the block length. -/
noncomputable def penalty (b i : ℕ) (B : Finset (Finset α)) (x : α → Bool) : ℝ :=
  let m : ℕ := 2^i*b^2
  (m : ℝ)^6 * (misses B x - B.card * (1-1/(b:ℝ))^m)^2

theorem penalty_nonneg (b i : ℕ) (B : Finset (Finset α)) (x : α → Bool) :
    0 ≤ penalty b i B x := by
  unfold penalty
  dsimp only
  positivity

/-- Conditional penalty for arbitrary omission probabilities. A pivot fixed
inside a block makes its product zero. A fixed omission contributes factor one. -/
theorem expectation_penalty {B : Finset (Finset α)} (hB : (B : Set (Finset α)).PairwiseDisjoint id)
    {d : α → ℝ} (hd : ∀ a, 0 ≤ d a ∧ d a ≤ 1) (b i : ℕ) :
    expectation (tensor fun a => bernoulliVec (d a)) (penalty b i B) =
      let m : ℕ := 2^i*b^2
      (m:ℝ)^6 * ((∑ A ∈ B, ((∏ a ∈ A, d a) - (∏ a ∈ A, d a)^2)) +
        ((∑ A ∈ B, ∏ a ∈ A, d a) - B.card * (1-1/(b:ℝ))^m)^2) := by
  have hw := isProbVec_tensor fun a => isProbVec_bernoulliVec (hd a).1 (hd a).2
  unfold penalty
  dsimp only
  rw [expectation_const_mul, expectation_sq_sub hw.sum_eq_one, variance_misses hd hB,
    expectation_misses hd]

theorem total_block_size_le {B : Finset (Finset α)} {m : ℕ}
    (hB : (B : Set (Finset α)).PairwiseDisjoint id) (hs : ∀ A ∈ B, A.card = m) :
    B.card * m ≤ Fintype.card α := by
  have h := card_le_univ (B.biUnion id)
  rw [card_biUnion hB] at h
  simpa only [id_eq, sum_congr rfl hs, sum_const, smul_eq_mul] using h

/-- The initial mean of the missed count at any common block size. -/
theorem mean_count {B : Finset (Finset α)} {b m : ℕ} (hb : 40 ≤ b)
    (hs : ∀ A ∈ B, A.card = m) :
    expectation (tensor fun _ : α => bernoulliVec (1-1/(b:ℝ))) (misses B) =
      B.card * (1-1/(b:ℝ))^m := by
  rw [expectation_misses (fun _ => omission_rate hb)]
  calc
    _ = ∑ _A ∈ B, (1-1/(b:ℝ))^m :=
      sum_congr rfl fun A hA => by rw [prod_const, hs A hA]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem scaled_mean {b i c n : ℕ} (hb : 40 ≤ b) (ht : c * (2^i*b^2) ≤ n) :
    let m : ℕ := 2^i*b^2
    (m:ℝ)^6 * (c * (1-1/(b:ℝ))^m) ≤ n * (1/8 * (1/2 : ℝ)^i) := by
  intro m
  have hm : (c:ℝ)*m ≤ n := by exact_mod_cast ht
  calc
    _ = ((c:ℝ)*m) * ((m:ℝ)^5 * (1-1/(b:ℝ))^m) := by ring
    _ ≤ _ := mul_le_mul hm (dyadic_decay hb i)
      (mul_nonneg (by positivity) (pow_nonneg (omission_rate hb).1 _)) (Nat.cast_nonneg _)

/-- The expected penalty decays geometrically, uniformly in the word. -/
theorem expectation_penalty_le {B : Finset (Finset α)} {b i : ℕ} (hb : 40 ≤ b)
    (hB : (B : Set (Finset α)).PairwiseDisjoint id)
    (hs : ∀ A ∈ B, A.card = 2^i*b^2) :
    expectation (tensor fun _ : α => bernoulliVec (1-1/(b:ℝ))) (penalty b i B) ≤
      Fintype.card α * (1/8 * (1/2 : ℝ)^i) := by
  have hd := fun _ : α => omission_rate hb
  unfold penalty
  dsimp only
  rw [expectation_const_mul, ← mean_count hb hs]
  exact (mul_le_mul_of_nonneg_left (variance_misses_le hd hB) (by positivity)).trans
    (by rw [mean_count hb hs]; exact scaled_mean hb (total_block_size_le hB hs))

/-- A bound on the squared penalty forces the deterministic count bound. -/
theorem count_of_penalty {B : Finset (Finset α)} {b i : ℕ} (hb : 40 ≤ b)
    (hB : (B : Set (Finset α)).PairwiseDisjoint id) (hs : ∀ A ∈ B, A.card = 2^i*b^2)
    (x : α → Bool) (hx : penalty b i B x ≤ 3/4 * (Fintype.card α : ℝ)^2) :
    (B.filter fun A => Disjoint A (names x)).card * (2^i*b^2)^3 ≤ Fintype.card α := by
  let m : ℕ := 2^i*b^2
  let μ := B.card * (1-1/(b:ℝ))^m
  have hm : (1:ℝ) ≤ m := by
    have : 0 < b := by omega
    exact_mod_cast (show 1 ≤ m by unfold m; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hμ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (omission_rate hb).1 _)
  have hmean : (m:ℝ)^3 * μ ≤ (Fintype.card α:ℝ) * (1/8) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (show 3 ≤ 6 by decide)) hμ).trans ?_
    refine (scaled_mean hb (total_block_size_le hB hs)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))) (Nat.cast_nonneg _)
  have hsq : ((m:ℝ)^3 * (misses B x - μ))^2 ≤ (7/8 * (Fintype.card α:ℝ))^2 := by
    rw [mul_pow, ← pow_mul]
    refine hx.trans ?_
    linarith only [sq_nonneg (Fintype.card α:ℝ)]
  have hdev := le_of_sq_le_sq hsq (by positivity)
  rw [misses_eq_card] at hdev
  have h : ((B.filter fun A => Disjoint A (names x)).card : ℝ) * (m:ℝ)^3 ≤
      (Fintype.card α:ℝ) := by linarith only [hmean, hdev]
  exact_mod_cast h

end RankingsWithoutFrequencies.Foundations.Choice.PivotSelection
