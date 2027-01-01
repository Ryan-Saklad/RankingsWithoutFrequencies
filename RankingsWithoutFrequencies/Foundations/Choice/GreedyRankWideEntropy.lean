module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideScores
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideQuery
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Bounding the reply alphabet by the mean score capacity -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakBatch

open Finset RankingsWithoutFrequencies.Foundations.Sequence

/-- If m counters have d(a)+1 possible readings each and the sum of
their upper bounds d(a) is at most 2t, their joint alphabet has size
at most (1+t/m)^(2m). -/
theorem score_alphabet_bound {A : Type*} [Fintype A] [DecidableEq A] (d : A → ℕ)
    {m t : ℕ} (hm : 0 < m) (size : Fintype.card A = m) (sum : ∑ a, d a ≤ 2*t) :
    (Fintype.card (∀ a, Fin (d a + 1)) : ℝ) ≤ (1+(t : ℝ)/m)^(2*m) := by
  let z (a : A) := (d a : ℝ) + 1
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have nn (a : A) : 0 ≤ z a := by unfold z; positivity
  have mean := Real.geom_mean_le_arith_mean Finset.univ (fun _ : A => (1 : ℝ)) z
    (fun _ _ => zero_le_one) (by simpa [size] using pos) fun a _ => nn a
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,size,nsmul_eq_mul,mul_one] at mean
  have p0 : 0 ≤ ∏ a, z a := prod_nonneg fun a _ => nn a
  have prodBound := pow_le_pow_left₀ (Real.rpow_nonneg p0 _) mean m
  rw [Real.rpow_inv_natCast_pow p0 hm.ne'] at prodBound
  have total : ∑ a, z a ≤ 2*(t : ℝ) + m := by
    simp only [z,sum_add_distrib,sum_const,card_univ,size,nsmul_eq_mul,mul_one]
    exact add_le_add_left (by exact_mod_cast sum) _
  have divisor : (∑ a, z a) / m ≤ (1+(t : ℝ)/m)^2 := by
    apply (div_le_iff₀ pos).mpr
    refine total.trans ?_
    have eq : (t : ℝ)/m*m = t := div_mul_cancel₀ _ pos.ne'
    nlinarith only [eq,mul_nonneg (sq_nonneg ((t : ℝ)/m)) pos.le]
  rw [Fintype.card_pi,pow_mul]
  simp only [Fintype.card_fin,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  exact prodBound.trans (pow_le_pow_left₀ (Real.rpow_nonneg p0 _ |>.trans mean) divisor m)

/-- On any injective choice family with a single variable class per test,
at most (1+t/(sn))^(2snq) inputs can be recovered correctly, where s is
the number of classes and n the number of names. -/
theorem SingleVariable.wide_count {V J P : Type*} [Fintype V] [LinearOrder V]
    [Fintype J] [DecidableEq J] [Fintype P] {r : J → P → Equiv.Perm V}
    (unique : SingleVariable rankComparisonBit r) (Z : Finset (Equiv.Perm V))
    (inj : Function.Injective (choicePopulation r Z))
    {m : ℕ} (hm : 0 < m) (size : Fintype.card J * Fintype.card V = m)
    (t q : ℕ) (T : QueryTree (Finset (V × V)) (Set (V × V → Bool)) (Finset (Equiv.Perm V)))
    (paths : ∀ c, T.depth (reply rankComparisonBit (choicePopulation r Z c)) ≤ q ∧
      ∀ S ∈ T.queries (reply rankComparisonBit (choicePopulation r Z c)), S.card ≤ t) :
    (((univ.image (choicePopulation r Z)).filter fun A =>
      T.run (reply rankComparisonBit A) = A).card : ℝ) ≤ (1+(t : ℝ)/m)^(2*m*q) := by
  let b := (1+(t : ℝ)/m)^(2*m)
  have low : 1 ≤ b := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  let _ : NeZero ⌊b⌋₊ := ⟨(Nat.floor_pos.mpr low).ne'⟩
  have codes (S : Finset (V × V)) (hs : S.card ≤ t) :
      ∃ u : (J → P) → Fin ⌊b⌋₊, ∀ c e, u c = u e →
        reply rankComparisonBit (choicePopulation r Z c) S =
          reply rankComparisonBit (choicePopulation r Z e) S := by
    obtain ⟨d,total,v,read⟩ := unique.score_code Z S
    obtain ⟨e⟩ : Nonempty ((∀ a, Fin (d a + 1)) ↪ Fin ⌊b⌋₊) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin]
      exact Nat.le_floor (score_alphabet_bound d hm (by rwa [Fintype.card_prod])
        (total.trans (Nat.mul_le_mul_left _ hs)))
    exact ⟨fun c => e (v c), fun c f eq => read c f (e.injective eq)⟩
  have count := count_answer_codes _ inj t q codes T paths
  rw [Fintype.card_fin] at count
  calc
    _ ≤ (⌊b⌋₊ : ℝ)^q := by exact_mod_cast count
    _ ≤ b^q := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans low)) q
    _ = _ := (pow_mul _ _ _).symm

end RankingsWithoutFrequencies.Foundations.Choice.WeakBatch
