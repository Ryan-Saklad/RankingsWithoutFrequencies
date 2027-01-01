module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! # Möbius inversion on finite posets and on subset lattices

For a function `v` on a locally finite poset with a least element, its Möbius
coefficients `∑ y ≤ x, μ(y, x) v y` are the unique coefficients whose sums
below each point recover `v`. Dually, a function `f` on a finite poset is
recovered from its upper sums `∑ z ≥ y, f z` by `f x = ∑ y, μ(x, y) ·(upper sum at y)`.
Both inversions use Mathlib's `IncidenceAlgebra.mu`.

* `sum_Iic_moebius`: summing the Möbius coefficients below `x` gives `v x`;
  `moebius_sum_Iic`: the coefficients of the lower sums of `e` are `e`.
* `sum_Ici_moebius`, `moebius_sum_Ici` and `sum_Ici_eqOn_upperSet_iff`: the
  same in the upper orientation, and two functions agree on an upper set
  exactly when their upper sums agree there.
* `lowerSet_observation`: values observed on a lower set `D` fix exactly the
  Möbius coefficients indexed by `D`; the coefficients outside `D` take every
  value. `moebius_functional_eq_iff` is the resulting identification criterion
  for a linear functional of the coefficients.
* `eq_sum_mu_mul_upperSum` and `upperSum_eqOn_iff`: upper sums observed on any
  family `O` determine a function up to the directions `x ↦ μ(x, t)` with
  `t ∉ O`.
* `mu_finset`: on the subsets of a type, `μ(A, B) = (-1) ^ |B \ A|` when
  `A ⊆ B`, and `0` otherwise; `sum_Iic_mu_finset` and `sum_Iic_mu_pair` are
  the coefficients as alternating sums and at a pair.
* `sum_filter_inter_mu`: the pushforward of the direction `s ↦ μ(s, T)` under
  `s ↦ s ∩ P` is `μ(·, T)` when `T ⊆ P` and vanishes otherwise.
-/

namespace RankingsWithoutFrequencies.Foundations.Combinatorics

open Finset IncidenceAlgebra

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

section Bot

variable [OrderBot α]

/-- Summing the Möbius coefficients below `x` recovers the value at `x`. -/
theorem sum_Iic_moebius (v : α → ℝ) (x : α) :
    ∑ y ∈ Iic x, ∑ z ∈ Iic y, mu ℝ z y * v z = v x := by
  rw [sum_comm' (t' := Iic x) (s' := fun z => Icc z x) (fun y z => by
    simp only [mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, h1⟩, h2.trans h1⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨h2, h1⟩⟩)]
  simp_rw [← sum_mul, sum_Icc_mu_right (𝕜 := ℝ)]
  simp

/-- The Möbius coefficients of the lower sums `x ↦ ∑ y ≤ x, e y` are `e`. -/
theorem moebius_sum_Iic (e : α → ℝ) (x : α) :
    ∑ y ∈ Iic x, mu ℝ y x * ∑ z ∈ Iic y, e z = e x :=
  (moebius_inversion_bot e (fun y => ∑ z ∈ Iic y, e z) (fun _ => rfl) x).symm

/-- Values on a lower set and Möbius coefficients on the same set determine
each other. -/
theorem moebius_eqOn_lowerSet_iff {D : Set α} (hD : IsLowerSet D) (v w : α → ℝ) :
    (∀ x ∈ D, v x = w x) ↔
      ∀ x ∈ D, ∑ y ∈ Iic x, mu ℝ y x * v y = ∑ y ∈ Iic x, mu ℝ y x * w y := by
  constructor
  · intro h x hx
    exact sum_congr rfl fun y hy => by rw [h y (hD (mem_Iic.mp hy) hx)]
  · intro h x hx
    rw [← sum_Iic_moebius v x, ← sum_Iic_moebius w x]
    exact sum_congr rfl fun y hy => h y (hD (mem_Iic.mp hy) hx)

/-- The Möbius coefficients outside a lower set are free: every choice of them
is attained by a function with prescribed values on the lower set. -/
theorem exists_eqOn_lowerSet_moebius {D : Set α} (hD : IsLowerSet D) (v c : α → ℝ) :
    ∃ w : α → ℝ, (∀ x ∈ D, w x = v x) ∧
      ∀ x ∉ D, ∑ y ∈ Iic x, mu ℝ y x * w y = c x := by
  classical
  let e : α → ℝ := fun x => if x ∈ D then ∑ y ∈ Iic x, mu ℝ y x * v y else c x
  let w : α → ℝ := fun x => ∑ y ∈ Iic x, e y
  have coeff (x : α) : ∑ y ∈ Iic x, mu ℝ y x * w y = e x :=
    (moebius_inversion_bot e w (fun _ => rfl) x).symm
  refine ⟨w, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← sum_Iic_moebius v x]
    exact sum_congr rfl fun y hy => ite_eq_left (hD (mem_Iic.mp hy) hx)
  · rw [coeff]
    exact ite_eq_right hx

/-- **Observations on a lower set.** Values of `w` observed on a lower set `D`
agree with those of `v` exactly when the Möbius coefficients of `w` and `v`
indexed by `D` agree, and the coefficients indexed by the points outside `D`
take every prescribed value under these observations. -/
theorem lowerSet_observation {D : Set α} (hD : IsLowerSet D) (v : α → ℝ) :
    (∀ w : α → ℝ, (∀ x ∈ D, w x = v x) ↔
      ∀ x ∈ D, ∑ y ∈ Iic x, mu ℝ y x * w y = ∑ y ∈ Iic x, mu ℝ y x * v y) ∧
    ∀ c : α → ℝ, ∃ w : α → ℝ, (∀ x ∈ D, w x = v x) ∧
      ∀ x ∉ D, ∑ y ∈ Iic x, mu ℝ y x * w y = c x :=
  ⟨fun w => moebius_eqOn_lowerSet_iff hD w v, exists_eqOn_lowerSet_moebius hD v⟩

/-- A linear functional `∑ x, a x · (coefficient at x)` of the Möbius
coefficients is fixed by the values on a lower set `D` exactly when it puts no
weight outside `D`. -/
theorem moebius_functional_eq_iff [Fintype α] {D : Set α} (hD : IsLowerSet D)
    (a v : α → ℝ) :
    (∀ w : α → ℝ, (∀ x ∈ D, w x = v x) →
      ∑ x, a x * ∑ y ∈ Iic x, mu ℝ y x * w y = ∑ x, a x * ∑ y ∈ Iic x, mu ℝ y x * v y) ↔
      ∀ x ∉ D, a x = 0 := by
  classical
  constructor
  · intro h x hx
    obtain ⟨w, agree, free⟩ := exists_eqOn_lowerSet_moebius hD v
      (fun y => ∑ z ∈ Iic y, mu ℝ z y * v z + if y = x then 1 else 0)
    have same := (moebius_eqOn_lowerSet_iff hD w v).mp agree
    have term (y : α) : a y * ∑ z ∈ Iic y, mu ℝ z y * w z =
        a y * ∑ z ∈ Iic y, mu ℝ z y * v z + if y = x then a y else 0 := by
      by_cases hy : y ∈ D
      · have hne : y ≠ x := fun e => hx (e ▸ hy)
        rw [same y hy, ite_eq_right hne, add_zero]
      · rw [free y hy]
        by_cases e : y = x
        · subst e
          simp [mul_add]
        · simp [e]
    have eq := h w agree
    rw [sum_congr rfl fun y _ => term y, sum_add_distrib] at eq
    simpa using eq
  · intro h w agree
    have same := (moebius_eqOn_lowerSet_iff hD w v).mp agree
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ D
    · rw [same x hx]
    · rw [h x hx, zero_mul, zero_mul]

end Bot

section UpperSums

variable [OrderTop α]

/-- Summing the upper Möbius coefficients `∑ z ≥ y, μ(y, z) g z` above `x`
recovers the value at `x`. -/
theorem sum_Ici_moebius (g : α → ℝ) (x : α) :
    ∑ y ∈ Ici x, ∑ z ∈ Ici y, mu ℝ y z * g z = g x := by
  rw [sum_comm' (t' := Ici x) (s' := fun z => Icc x z) (fun y z => by
    simp only [mem_Ici, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h1.trans h2⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩⟩)]
  simp_rw [← sum_mul, sum_Icc_mu_left (𝕜 := ℝ)]
  simp

/-- The upper Möbius coefficients of the upper sums `x ↦ ∑ y ≥ x, f y` are `f`. -/
theorem moebius_sum_Ici (f : α → ℝ) (x : α) :
    ∑ y ∈ Ici x, mu ℝ x y * ∑ z ∈ Ici y, f z = f x :=
  (moebius_inversion_top f (fun y => ∑ z ∈ Ici y, f z) (fun _ => rfl) x).symm

/-- **Upper sums on an upper set.** Two functions agree on an upper set `U`
exactly when their upper sums agree at every point of `U`. -/
theorem sum_Ici_eqOn_upperSet_iff {U : Set α} (hU : IsUpperSet U) (f g : α → ℝ) :
    (∀ x ∈ U, f x = g x) ↔ ∀ x ∈ U, ∑ y ∈ Ici x, f y = ∑ y ∈ Ici x, g y := by
  constructor
  · intro h x hx
    exact sum_congr rfl fun y hy => h y (hU (mem_Ici.mp hy) hx)
  · intro h x hx
    rw [← moebius_sum_Ici f x, ← moebius_sum_Ici g x]
    exact sum_congr rfl fun y hy => by rw [h y (hU (mem_Ici.mp hy) hx)]

end UpperSums

section Top

variable [Fintype α] [OrderTop α] [DecidableLE α]

/-- **Upper-sum inversion.** A function is recovered from its sums over the
points above each point. -/
theorem eq_sum_mu_mul_upperSum (f : α → ℝ) (x : α) :
    f x = ∑ y, mu ℝ x y * ∑ z, if y ≤ z then f z else 0 := by
  have upper (y : α) : (∑ z, if y ≤ z then f z else 0) = ∑ z ∈ Ici y, f z := by
    rw [← sum_filter]
    congr 1
    ext z
    simp
  rw [moebius_inversion_top f (fun y => ∑ z, if y ≤ z then f z else 0) upper x]
  refine sum_subset (subset_univ _) fun y _ hy => ?_
  rw [apply_eq_zero_of_not_le (fun h => hy (mem_Ici.mpr h)) (mu ℝ), zero_mul]

omit [OrderTop α] in
/-- The upper sums of the direction `x ↦ μ(x, t)` vanish except at `t`. -/
theorem upperSum_mu (x t : α) :
    ∑ y, (if x ≤ y then mu ℝ y t else 0) = if x = t then 1 else 0 := by
  rw [← sum_Icc_mu_left (𝕜 := ℝ) x t, ← sum_filter]
  symm
  refine sum_subset (fun y hy => ?_) (fun y hy hy' => ?_)
  · simp only [mem_filter, mem_univ, true_and]
    exact (mem_Icc.mp hy).1
  · apply apply_eq_zero_of_not_le
    intro hyt
    exact hy' (mem_Icc.mpr ⟨(mem_filter.mp hy).2, hyt⟩)

/-- **Upper sums observed on a family.** Two functions have the same upper sums
at every point of `O` exactly when they differ by a combination of the
directions `x ↦ μ(x, t)` indexed by the points `t` outside `O`. -/
theorem upperSum_eqOn_iff (O : Set α) (f f' : α → ℝ) :
    (∀ x ∈ O, (∑ y, if x ≤ y then f y else 0) = ∑ y, if x ≤ y then f' y else 0) ↔
      ∃ c : α → ℝ, (∀ t ∈ O, c t = 0) ∧ ∀ x, f x = f' x + ∑ t, c t * mu ℝ x t := by
  constructor
  · intro h
    refine ⟨fun t => (∑ y, if t ≤ y then f y else 0) - ∑ y, if t ≤ y then f' y else 0,
      fun t ht => sub_eq_zero.mpr (h t ht), fun x => ?_⟩
    have inv := eq_sum_mu_mul_upperSum (fun y => f y - f' y) x
    have split (y : α) : (∑ z, if y ≤ z then f z - f' z else 0) =
        (∑ z, if y ≤ z then f z else 0) - ∑ z, if y ≤ z then f' z else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by split_ifs <;> ring
    simp only [split] at inv
    have key : f x - f' x = ∑ t, ((∑ y, if t ≤ y then f y else 0) -
        ∑ y, if t ≤ y then f' y else 0) * mu ℝ x t := by
      rw [inv]
      exact sum_congr rfl fun t _ => mul_comm _ _
    linarith
  · rintro ⟨c, hc, hf⟩ x hx
    have split (y : α) : (if x ≤ y then f y else 0) =
        (if x ≤ y then f' y else 0) + ∑ t, c t * (if x ≤ y then mu ℝ y t else 0) := by
      split_ifs <;> simp [hf y]
    rw [sum_congr rfl fun y _ => split y, sum_add_distrib, sum_comm (s := univ) (t := univ)]
    simp_rw [← mul_sum, upperSum_mu]
    simp [hc x hx]

end Top

section Subsets

variable {I : Type*} [DecidableEq I]

/-- **The Möbius function of a subset lattice.** `μ(A, B) = (-1) ^ |B \ A|`
when `A ⊆ B`, and `0` otherwise. -/
theorem mu_finset (A B : Finset I) :
    mu ℝ A B = if A ⊆ B then (-1 : ℝ) ^ (B \ A).card else 0 := by
  let g : IncidenceAlgebra ℝ (Finset I) :=
    ⟨fun A B => if A ⊆ B then (-1 : ℝ) ^ (B \ A).card else 0, fun _ _ h => ite_eq_right h⟩
  have alt (A C : Finset I) (hAC : A ⊆ C) :
      ∑ B ∈ Icc A C, (-1 : ℝ) ^ (B \ A).card = if A = C then 1 else 0 := by
    have disj (D : Finset I) (hD : D ∈ (C \ A).powerset) : Disjoint A D :=
      disjoint_of_subset_right (mem_powerset.mp hD) disjoint_sdiff
    rw [Icc_eq_image_powerset hAC, sum_image (by
      intro D hD D' hD' e
      have h := congrArg (· \ A) e
      simp only at h
      rwa [union_sdiff_cancel_left (disj D hD), union_sdiff_cancel_left (disj D' hD')] at h)]
    rw [sum_congr rfl fun D hD => by rw [union_sdiff_cancel_left (disj D hD)]]
    have h := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := C \ A))
    push_cast at h
    rw [h]
    by_cases e : A = C
    · subst e
      simp
    · have ne : C \ A ≠ ∅ := fun h => e (subset_antisymm hAC (sdiff_eq_empty_iff_subset.mp h))
      simp [e, ne]
  have hg : g * zeta ℝ = 1 := by
    ext A C hAC
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, ← alt A C hAC]
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hB
    have h1' : A ⊆ B := h1
    change (if A ⊆ B then (-1 : ℝ) ^ (B \ A).card else 0) * zeta ℝ B C = _
    rw [ite_eq_left h1', zeta_apply, ite_eq_left h2, mul_one]
  have eq : mu ℝ = g := by
    calc mu ℝ = (g * zeta ℝ) * mu ℝ := by rw [hg, one_mul]
      _ = g := by rw [mul_assoc, zeta_mul_mu, mul_one]
  rw [eq]
  rfl

/-- **Subset Möbius coefficients as an alternating sum.** The coefficient of a
set function at `T` is `∑ A ⊆ T, (-1) ^ |T \ A| v A`. -/
theorem sum_Iic_mu_finset (v : Finset I → ℝ) (T : Finset I) :
    ∑ A ∈ Iic T, mu ℝ A T * v A = ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T \ A).card * v A := by
  rw [Iic_eq_powerset]
  exact sum_congr rfl fun A hA => by rw [mu_finset, ite_eq_left (mem_powerset.mp hA)]

/-- The subset Möbius coefficient at a pair is the second difference
`v {i, j} - v {i} - v {j} + v ∅`. -/
theorem sum_Iic_mu_pair (v : Finset I → ℝ) {i j : I} (hij : i ≠ j) :
    ∑ A ∈ Iic ({i, j} : Finset I), mu ℝ A {i, j} * v A =
      v {i, j} - v {i} - v {j} + v ∅ := by
  have hi : i ∉ ({j} : Finset I) := by simpa using hij
  have hj : ({j} : Finset I).powerset = {∅, {j}} := by
    ext t
    simp [subset_singleton_iff]
  have hne : (∅ : Finset I) ≠ {j} := (singleton_nonempty j).ne_empty.symm
  rw [sum_Iic_mu_finset, sum_powerset_insert hi, hj, sum_pair hne, sum_pair hne]
  have c2 : (({i, j} : Finset I) \ ∅).card = 2 := by simp [card_pair hij]
  have c1 : (({i, j} : Finset I) \ {j}).card = 1 := by
    rw [insert_sdiff_of_notMem _ hi]
    simp
  have c1' : (({i, j} : Finset I) \ insert i ∅).card = 1 := by
    rw [insert_empty_eq, show ({i, j} : Finset I) = insert i {j} from rfl,
      insert_sdiff_of_mem _ (mem_singleton_self i), sdiff_singleton_eq_erase,
      erase_eq_of_notMem hi, card_singleton]
  have c0 : (({i, j} : Finset I) \ insert i {j}).card = 0 := by simp
  rw [c2, c1, c1', c0, insert_empty_eq]
  ring

end Subsets

section FiniteSubsets

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Projecting a Möbius direction.** Summing `μ(s, T)` over the sets `s`
with `s ∩ P = a` gives `μ(a, T)` when `T ⊆ P`, and `0` otherwise: the
pushforward of the direction `s ↦ μ(s, T)` under intersection with `P`
vanishes unless `P` retains all of `T`. -/
theorem sum_filter_inter_mu (T P a : Finset I) :
    ∑ s ∈ univ.filter (fun s => s ∩ P = a), mu ℝ s T = if T ⊆ P then mu ℝ a T else 0 := by
  let h : Finset I → ℝ := fun b => ∑ s ∈ univ.filter (fun s => s ∩ P = b), mu ℝ s T
  let g : Finset I → ℝ := fun b => if T ⊆ P then mu ℝ b T else 0
  have upper (S : Finset I) :
      (∑ b, if S ≤ b then h b else 0) = ∑ b, if S ≤ b then g b else 0 := by
    have lhs : (∑ b, if S ≤ b then h b else 0) = if S ⊆ P ∧ S = T then 1 else 0 := by
      calc (∑ b, if S ≤ b then h b else 0)
          = ∑ b, ∑ s ∈ univ.filter (fun s => s ∩ P = b),
              (if S ≤ s ∩ P then mu ℝ s T else 0) := by
            refine sum_congr rfl fun b _ => ?_
            by_cases hb : S ≤ b
            · rw [ite_eq_left hb]
              exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2, ite_eq_left hb]
            · rw [ite_eq_right hb]
              exact (sum_eq_zero fun s hs => by rw [(mem_filter.mp hs).2, ite_eq_right hb]).symm
        _ = ∑ s, if S ≤ s ∩ P then mu ℝ s T else 0 := sum_fiberwise _ _ _
        _ = _ := by
            by_cases hSP : S ⊆ P
            · have e (s : Finset I) : S ≤ s ∩ P ↔ S ≤ s :=
                ⟨fun h' => h'.trans inter_subset_left, fun h' => subset_inter h' hSP⟩
              simp only [e]
              rw [upperSum_mu]
              simp [hSP]
            · have e (s : Finset I) : ¬ (S ≤ s ∩ P) := fun h' => hSP (h'.trans inter_subset_right)
              simp [e, hSP]
    have rhs : (∑ b, if S ≤ b then g b else 0) = if T ⊆ P ∧ S = T then 1 else 0 := by
      by_cases hTP : T ⊆ P
      · simp only [g, ite_eq_left hTP]
        rw [upperSum_mu]
        simp [hTP]
      · simp [g, hTP]
    rw [lhs, rhs]
    by_cases hST : S = T
    · subst hST
      rfl
    · simp [hST]
  have e := eq_sum_mu_mul_upperSum h a
  simp_rw [upper] at e
  rw [← eq_sum_mu_mul_upperSum g a] at e
  exact e

end FiniteSubsets

end RankingsWithoutFrequencies.Foundations.Combinatorics
