module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotPenalty

@[expose] public section

/-! # One conditional score for all words and lengths

The score measures the pivot count and the sum of the scaled deviations over
all active words and scales. Its initial expectation is at most three quarters
of the square of the number of names. No independence between different words
or scales is required.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.PivotSelection

open Finset
open RankingsWithoutFrequencies.Foundations.Decision
open RankingsWithoutFrequencies.Foundations.Probability

variable {α σ : Type*} [Fintype α] [DecidableEq α]
variable (W : Finset σ) (B : σ → ℕ → Finset (Finset α))

/-- The pivot count term plus one squared penalty per word and scale. -/
noncomputable def score (b : ℕ) (x : α → Bool) : ℝ :=
  (b:ℝ) * Fintype.card α / 2 * (names x).card +
    ∑ w ∈ W, ∑ i ∈ range (Fintype.card α), penalty b i (B w i) x

/-- At any stage the expected score splits into the expected pivot count
and the individual conditional penalties computed by `expectation_penalty`. -/
theorem expected_score {d : α → ℝ} (hd : ∀ a, 0 ≤ d a ∧ d a ≤ 1) (b : ℕ) :
    expectation (tensor fun a => bernoulliVec (d a)) (score W B b) =
      (b:ℝ) * Fintype.card α / 2 * (∑ a, (1-d a)) +
        ∑ w ∈ W, ∑ i ∈ range (Fintype.card α),
          expectation (tensor fun a => bernoulliVec (d a)) (penalty b i (B w i)) := by
  unfold score
  simp only [expectation_add, expectation_const_mul, expectation_names hd, expectation_sum]

theorem initial_score_le {b : ℕ} (hb : 40 ≤ b) (hw : W.card ≤ Fintype.card α)
    (hd : ∀ w ∈ W, ∀ i, (B w i : Set (Finset α)).PairwiseDisjoint id)
    (hs : ∀ w ∈ W, ∀ i, ∀ A ∈ B w i, A.card = 2^i*b^2) :
    expectation (tensor fun _ : α => bernoulliVec (1-1/(b:ℝ))) (score W B b) ≤
      3/4 * (Fintype.card α:ℝ)^2 := by
  let n := Fintype.card α
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hw' : (W.card:ℝ) ≤ n := by exact_mod_cast hw
  have hnames : (b:ℝ) * n / 2 * (∑ _a : α, (1-(1-1/(b:ℝ)))) = (n:ℝ)^2/2 := by
    rw [sum_const, sub_sub_cancel, card_univ, nsmul_eq_mul]
    change (b:ℝ) * n / 2 * (n * (1/(b:ℝ))) = (n:ℝ)^2 / 2
    field_simp
  rw [expected_score W B (fun _ => omission_rate hb), hnames]
  have hword (w : σ) (h : w ∈ W) :
      (∑ i ∈ range n, expectation (tensor fun _ : α => bernoulliVec (1-1/(b:ℝ)))
        (penalty b i (B w i))) ≤ (n:ℝ) * (1/4) := by
    refine (sum_le_sum (s := range n) (fun i _ => expectation_penalty_le hb
      (hd w h i) (hs w h i))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (dyadic_sum_le n) (Nat.cast_nonneg _)
  have htotal := sum_le_sum hword
  rw [sum_const, nsmul_eq_mul] at htotal
  have hbound := htotal.trans (mul_le_mul_of_nonneg_right hw' (by positivity))
  change (n:ℝ)^2/2 + _ ≤ 3/4 * (n:ℝ)^2
  linarith only [hbound]

private theorem word_nonneg (b : ℕ) (x : α → Bool) (w : σ) :
    0 ≤ ∑ i ∈ range (Fintype.card α), penalty b i (B w i) x :=
  sum_nonneg fun _ _ => penalty_nonneg _ _ _ _

/-- Any assignment within the score bound selects at most three halves of
the nominal budget. -/
theorem names_of_score {b k : ℕ} (hb : 40 ≤ b) (hn : Fintype.card α ≤ b*k)
    (x : α → Bool) (hx : score W B b x ≤ 3/4 * (Fintype.card α:ℝ)^2) :
    2 * (names x).card ≤ 3 * k := by
  have hbase : (b:ℝ) * Fintype.card α / 2 * (names x).card ≤
      3/4 * (Fintype.card α:ℝ)^2 :=
    (le_add_of_nonneg_right (sum_nonneg (s := W) fun w _ => word_nonneg B b x w)).trans hx
  rcases (Nat.zero_le (Fintype.card α)).eq_or_lt with hz | hp
  · have := card_le_univ (names x)
    omega
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hn0 : 0 < (Fintype.card α:ℝ) := by exact_mod_cast hp
  have hn' : (Fintype.card α:ℝ) ≤ (b:ℝ)*k := by exact_mod_cast hn
  have h : 2 * ((names x).card:ℝ) ≤ 3 * (k:ℝ) := by
    apply le_of_mul_le_mul_left _ (mul_pos hb0 hn0)
    linarith only [hbase, mul_le_mul_of_nonneg_right hn' hn0.le]
  exact_mod_cast h

/-- The same assignment controls the missed blocks for every word and scale.
Scales beyond the range used in the score have no blocks. -/
theorem misses_of_score {b : ℕ} (hb : 40 ≤ b)
    (hd : ∀ w ∈ W, ∀ i, (B w i : Set (Finset α)).PairwiseDisjoint id)
    (hs : ∀ w ∈ W, ∀ i, ∀ A ∈ B w i, A.card = 2^i*b^2)
    (x : α → Bool) (hx : score W B b x ≤ 3/4 * (Fintype.card α:ℝ)^2)
    (w : σ) (hw : w ∈ W) (i : ℕ) :
    ((B w i).filter (fun A => Disjoint A (names x))).card * (2^i*b^2)^3 ≤ Fintype.card α := by
  by_cases hi : i < Fintype.card α
  · apply count_of_penalty hb (hd w hw i) (hs w hw i) x
    have h₁ := single_le_sum (f := fun j => penalty b j (B w j) x)
      (fun j _ => penalty_nonneg b j (B w j) x) (mem_range.mpr hi)
    have h₂ := single_le_sum (fun w _ => word_nonneg B b x w) hw
    exact ((h₁.trans h₂).trans (le_add_of_nonneg_left
      (by positivity : 0 ≤ (b:ℝ) * Fintype.card α / 2 * (names x).card))).trans hx
  have he : B w i = ∅ := by
    refine eq_empty_of_forall_notMem fun A hA => hi (scale_lt_card hb ?_)
    rw [← hs w hw i A hA]
    exact card_le_univ _
  simp [he]

end RankingsWithoutFrequencies.Foundations.Choice.PivotSelection
