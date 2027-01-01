module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-! # Scaled cut loads for greedy ranking flows

A finite initial segment of the reciprocal scales 2, 3, 7, 43, 1807,
3263442 · 2, 3263442 · 4, … has total weight strictly below one.
At an edge of integer scaled load m ≥ 1 this leaves at least one unit
after rounding down all the coarser loads. The saved unit pays for
rounding errors at the finer scale. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

private theorem egyptian_weight (N : ℕ) :
    (1/2:ℝ) + 1/3 + 1/7 + 1/43 + 1/1807 +
      (∑ d ∈ range N, 1 / ((3263442:ℝ) * 2 ^ (d + 1))) =
      1 - 1 / ((3263442:ℝ) * 2 ^ N) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ← add_assoc, ih, pow_succ]
    field_simp
    ring

private theorem egyptian_floor_sum (t : ℝ) (N : ℕ) :
    ⌊t / 2⌋₊ + ⌊t / 3⌋₊ + ⌊t / 7⌋₊ + ⌊t / 43⌋₊ + ⌊t / 1807⌋₊ +
      (∑ d ∈ range N, ⌊t / (3263442 * 2 ^ (d + 1))⌋₊) < max 1 ⌊t⌋₊ := by
  let M := max 1 ⌊t⌋₊
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by unfold M; omega)
  have h (k : ℕ) (hk : 0 < k) :
      (⌊t / (k : ℝ)⌋₊ : ℝ) ≤ (M : ℝ) * (1 / k) := by
    rw [Nat.floor_div_natCast, ← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (by exact_mod_cast hk : 0 < (k : ℝ))).mpr
    exact_mod_cast (Nat.div_mul_le_self ⌊t⌋₊ k).trans (le_max_right 1 ⌊t⌋₊)
  have htail : (∑ d ∈ range N, (⌊t / (3263442 * 2 ^ (d + 1))⌋₊ : ℝ)) ≤
      (M : ℝ) * (∑ d ∈ range N, 1 / ((3263442:ℝ) * 2 ^ (d + 1))) := by
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      h (3263442 * 2 ^ (d + 1)) (by positivity)
  have hhead := add_le_add (add_le_add (add_le_add (add_le_add
    (h 2 (by decide)) (h 3 (by decide))) (h 7 (by decide)))
    (h 43 (by decide))) (h 1807 (by decide))
  have hbound := add_le_add hhead htail
  simp only [Nat.cast_ofNat, ← mul_add] at hbound
  rw [egyptian_weight] at hbound
  have hlt : 1 - 1 / ((3263442:ℝ) * 2 ^ N) < 1 := sub_lt_self _ (by positivity)
  have hfinal := hbound.trans_lt (mul_lt_of_lt_one_right hM hlt)
  exact_mod_cast hfinal

private theorem egyptian_edge (b : ℕ) (hb : 0 < b) (t : ℝ) (a : ℕ)
    (ha : 1/(b : ℝ) ≤ t → max 1 ⌊t⌋₊ ≤ a) (N : ℕ) :
    ⌊(b : ℝ) * t⌋₊ + (b - 1) * (⌊t / 2⌋₊ + ⌊t / 3⌋₊ + ⌊t / 7⌋₊ + ⌊t / 43⌋₊ + ⌊t / 1807⌋₊ +
      (∑ d ∈ range N, ⌊t / (3263442 * 2 ^ (d + 1))⌋₊)) ≤ (b + (b - 1)) * a := by
  have hs := egyptian_floor_sum t N
  have hb' : 0 < (b : ℝ) := by positivity
  by_cases he : 1 / (b : ℝ) ≤ t
  · specialize ha he
    have hf : ⌊(b : ℝ) * t⌋₊ < b * (a + 1) := by
      apply (Nat.floor_lt' (by positivity)).mpr
      push_cast
      exact mul_lt_mul_of_pos_left ((Nat.lt_floor_add_one t).trans_le
        (by exact_mod_cast Nat.add_le_add_right ((le_max_right 1 ⌊t⌋₊).trans ha) 1)) hb'
    have hmul := Nat.mul_le_mul_left (b - 1) (hs.trans_le ha)
    rw [Nat.mul_add, Nat.mul_one] at hf
    rw [Nat.mul_succ] at hmul
    rw [Nat.add_mul]
    omega
  · have ht : (b : ℝ) * t < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hb').mp (not_le.mp he)
    have hi : 1 / (b : ℝ) ≤ 1 := by rw [div_le_iff₀ hb', one_mul]; exact_mod_cast hb
    have h0 := (Nat.floor_eq_zero (a := t)).mpr ((not_le.mp he).trans_le hi)
    have h1 := (Nat.floor_eq_zero (a := (b : ℝ) * t)).mpr ht
    rw [h0, max_eq_left (by decide)] at hs
    rw [Nat.lt_one_iff.mp hs, h1, mul_zero, add_zero]
    exact Nat.zero_le _

private theorem scaled_egyptian_cut (b : ℕ) (hb : 0 < b) {X : Type*} (c : X → ℕ) (F : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (T : Finset X) (a : X → ℕ) (R : ℕ) (hR : R = ∑ e ∈ T, a e)
    (ha : ∀ e, h / (b : ℝ) ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e)
    (hcut : ∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ))
    (N : ℕ) :
    (b : ℝ) * F (h / (b : ℝ)) + ((b - 1 : ℕ) : ℝ) * (F (2 * h) / 2 + F (3 * h) / 3 + F (7 * h) / 7 +
      F (43 * h) / 43 + F (1807 * h) / 1807 +
      ∑ d ∈ range N, F ((3263442 * 2 ^ (d + 1)) * h) / (3263442 * 2 ^ (d + 1))) ≤
      ((b + (b - 1) : ℕ) : ℝ) * (h * R) := by
  let t (e : X) := (c e : ℝ) / h
  have hedge (e : X) := egyptian_edge b hb (t e) (a e)
    (fun he => ha e (by unfold t at he; convert (le_div_iff₀ hh).mp he using 1; ring)) N
  have hsum := sum_le_sum (s := T) (fun e _ => hedge e)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [sum_comm (s := T) (t := range N)] at hsum
  have hsmall : (b : ℝ) * F (h / (b : ℝ)) ≤ h * ((∑ e ∈ T, ⌊(b : ℝ) * t e⌋₊ : ℕ) : ℝ) := by
    have ht (e : X) : (c e : ℝ) / (h / (b : ℝ)) = (b : ℝ) * t e := by unfold t; field_simp
    have h0 := hcut (h / (b : ℝ)) (by positivity)
    simp only [ht] at h0
    exact (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (b : ℝ))).trans_eq (by field_simp)
  have hlarge (k : ℝ) (hk : 0 < k) :
      F (k * h) / k ≤ h * ((∑ e ∈ T, ⌊t e / k⌋₊ : ℕ) : ℝ) := by
    have ht (e : X) : (c e : ℝ) / (k * h) = t e / k := by unfold t; field_simp
    have h0 := hcut (k * h) (by positivity)
    simp only [ht] at h0
    rw [div_le_iff₀ hk]
    exact h0.trans_eq (by ring)
  have htail := sum_le_sum (s := range N) fun d _ => hlarge (3263442 * 2 ^ (d + 1)) (by positivity)
  have hhead := add_le_add (add_le_add (add_le_add (add_le_add
    (hlarge 2 (by norm_num)) (hlarge 3 (by norm_num))) (hlarge 7 (by norm_num)))
    (hlarge 43 (by norm_num))) (hlarge 1807 (by norm_num))
  refine (add_le_add hsmall (mul_le_mul_of_nonneg_left (add_le_add hhead htail)
    (by positivity : (0:ℝ) ≤ ((b - 1 : ℕ) : ℝ)))).trans ?_
  rw [hR, ← mul_sum]
  have hreal := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hsum) hh.le
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hreal ⊢
  convert hreal using 1 <;> ring

/-- A common cut bounding the flow profile at every positive scale controls
the weighted profile by eleven times the cut capacity at scale h, when
edges of load at least h/6 get at least one unit and edges of load at least
h get at least their integer scaled load. -/
theorem greedyRankEgyptianCut {X : Type*} (c : X → ℕ) (F : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (T : Finset X) (a : X → ℕ) (R : ℕ) (hR : R = ∑ e ∈ T, a e)
    (ha : ∀ e, h / 6 ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e)
    (hcut : ∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ))
    (N : ℕ) :
    6 * F (h / 6) + 5 * (F (2 * h) / 2 + F (3 * h) / 3 + F (7 * h) / 7 +
      F (43 * h) / 43 + F (1807 * h) / 1807 +
      ∑ d ∈ range N, F ((3263442 * 2 ^ (d + 1)) * h) / (3263442 * 2 ^ (d + 1))) ≤
      11 * (h * R) := by
  simpa only [show (6 - 1 : ℕ) = 5 from rfl, show (6 + 5 : ℕ) = 11 from rfl, Nat.cast_ofNat] using
    scaled_egyptian_cut 6 (by decide) c F h hh T a R hR ha hcut N

/-- A common cut bounding the flow profile at every positive scale controls
the weighted profile by fifteen times the cut capacity at scale h, when
edges of load at least h/8 get at least one unit and edges of load at least
h get at least their integer scaled load. -/
theorem greedyRankWeightedCut {X : Type*} (c : X → ℕ) (F : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (T : Finset X) (a : X → ℕ) (R : ℕ) (hR : R = ∑ e ∈ T, a e)
    (ha : ∀ e, h / 8 ≤ (c e : ℝ) → max 1 ⌊(c e : ℝ) / h⌋₊ ≤ a e)
    (hcut : ∀ y : ℝ, 0 < y → F y ≤ y * ((∑ e ∈ T, ⌊(c e : ℝ) / y⌋₊ : ℕ) : ℝ))
    (N : ℕ) :
    8 * F (h / 8) + 7 * (F (2 * h) / 2 + F (3 * h) / 3 + F (7 * h) / 7 +
      F (43 * h) / 43 + F (1807 * h) / 1807 +
      ∑ d ∈ range N, F ((3263442 * 2 ^ (d + 1)) * h) / (3263442 * 2 ^ (d + 1))) ≤
      15 * (h * R) := by
  simpa only [show (8 - 1 : ℕ) = 7 from rfl, show (8 + 7 : ℕ) = 15 from rfl, Nat.cast_ofNat] using
    scaled_egyptian_cut 8 (by decide) c F h hh T a R hR ha hcut N

end RankingsWithoutFrequencies.Foundations.Choice
