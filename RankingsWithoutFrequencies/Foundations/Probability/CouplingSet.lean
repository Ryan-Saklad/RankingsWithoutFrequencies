module

public import RankingsWithoutFrequencies.Foundations.Probability.Channel
public import RankingsWithoutFrequencies.Foundations.Probability.MaximalCoupling
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact

/-! # The set of couplings of two finite laws

For finite masses `p` on `X` and `q` on `Y` the couplings `{J | IsCoupling p q J}`
form a convex, closed and compact subset of `X → Y → ℝ`; it is nonempty exactly
when `p` and `q` are nonnegative with equal totals
(`setOf_isCoupling_nonempty_iff`). Couplings form a cone: sums of couplings
couple the sums of the marginals (`IsCoupling.add`), nonnegative multiples couple
the multiples (`IsCoupling.smul`), and a weighted sum of couplings couples the
weighted sums of the marginals (`IsCoupling.weightedSum`). With common marginals
this is the convex combination `IsCoupling.mix`.

Two couplings exist on every pair of nonnegative laws of equal total `m ≠ 0`: the
independent table `p x * q y / m` (`isCoupling_mul_div`; `isCoupling_mul` when
`m = 1`), and, when `p = q`, the diagonal table (`isCoupling_diag`), whose
disagreement is zero. A coupling has zero disagreement exactly when it is the
diagonal table of `p`, and then `p = q` (`IsCoupling.disagreement_eq_zero_iff`).

Disintegration: a table couples `p` with some law exactly when it is the joint
table `jointMass p K` of `p` with a row-stochastic kernel `K`, and the second
marginal is then `mixRows p K` (`isCoupling_iff_exists_isRowStochastic`). Rows of
zero mass are free; `IsCoupling.exists_isRowStochastic_jointMass_of_fill` fills them
with point masses along any map `X → Y`, so the column type need only receive a
map from the row type. Scaling by `c > 0` is a bijection of couplings
(`isCoupling_smul_iff`).

`IsCouplingFamily p q J` names the hypothesis that `J h g` couples `p h` with
`q g` for every pair of indices, representing a stepwise coupling of two kernels.

`isProbVec_pushMass`: the image of a probability vector under a map is a
probability vector. Read as a law on `X × Y`, a coupling has coordinate laws `p` and
`q` (`IsCoupling.pushMass_fst`, `IsCoupling.pushMass_snd`), and it vanishes on every
row or column of zero marginal mass (`IsCoupling.eq_zero_of_left_eq_zero`,
`IsCoupling.eq_zero_of_right_eq_zero`). -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Probability

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Cone

namespace IsCoupling

variable {p p' : X → ℝ} {q q' : Y → ℝ} {J K : X → Y → ℝ}

/-- The sum of two couplings couples the sums of the marginals. -/
theorem add (hJ : IsCoupling p q J) (hK : IsCoupling p' q' K) :
    IsCoupling (p + p') (q + q') (J + K) where
  nonneg x y := add_nonneg (hJ.nonneg x y) (hK.nonneg x y)
  row x := by simp only [Pi.add_apply, Finset.sum_add_distrib, hJ.row, hK.row]
  col y := by simp only [Pi.add_apply, Finset.sum_add_distrib, hJ.col, hK.col]

/-- A nonnegative multiple of a coupling couples the multiples of the marginals. -/
theorem smul (hJ : IsCoupling p q J) {c : ℝ} (hc : 0 ≤ c) :
    IsCoupling (c • p) (c • q) (c • J) where
  nonneg x y := by simpa only [Pi.smul_apply, smul_eq_mul] using mul_nonneg hc (hJ.nonneg x y)
  row x := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hJ.row]
  col y := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hJ.col]

/-- A nonnegatively weighted sum of couplings couples the weighted sums of their
marginals. -/
theorem weightedSum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {p : ι → X → ℝ} {q : ι → Y → ℝ}
    {J : ι → X → Y → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hJ : ∀ i ∈ s, IsCoupling (p i) (q i) (J i)) :
    IsCoupling (fun x => ∑ i ∈ s, w i * p i x) (fun y => ∑ i ∈ s, w i * q i y)
      (fun x y => ∑ i ∈ s, w i * J i x y) where
  nonneg x y := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) ((hJ i hi).nonneg x y)
  row x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, (hJ i hi).row]
  col y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, (hJ i hi).col]

/-- A convex combination of couplings of `p` and `q` is a coupling of `p` and `q`. -/
theorem convexCombination {ι : Type*} (s : Finset ι) {w : ι → ℝ} {J : ι → X → Y → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hJ : ∀ i ∈ s, IsCoupling p q (J i)) :
    IsCoupling p q (fun x y => ∑ i ∈ s, w i * J i x y) := by
  have h := weightedSum s hw (p := fun _ => p) (q := fun _ => q) hJ
  have hp : (fun x => ∑ i ∈ s, w i * p x) = p := by
    funext x; rw [← Finset.sum_mul, hw1, one_mul]
  have hq : (fun y => ∑ i ∈ s, w i * q y) = q := by
    funext y; rw [← Finset.sum_mul, hw1, one_mul]
  rw [hp, hq] at h
  exact h

/-- A two-point convex combination of couplings of `p` and `q` is a coupling. -/
theorem mix (hJ : IsCoupling p q J) (hK : IsCoupling p q K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsCoupling p q (fun x y => a * J x y + b * K x y) where
  nonneg x y := add_nonneg (mul_nonneg ha (hJ.nonneg x y)) (mul_nonneg hb (hK.nonneg x y))
  row x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hJ.row, hK.row, ← add_mul,
      hab, one_mul]
  col y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hJ.col, hK.col, ← add_mul,
      hab, one_mul]

/-- The point at parameter `t ∈ [0, 1]` on the segment from `J` to `K` is a coupling. -/
theorem interpolate (hJ : IsCoupling p q J) (hK : IsCoupling p q K) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) : IsCoupling p q (fun x y => (1 - t) * J x y + t * K x y) :=
  hJ.mix hK (sub_nonneg.mpr t1) t0 (by ring)

/-- The first marginal of a coupling with total one is a probability vector. -/
theorem isProbVec_left (hJ : IsCoupling p q J) (h1 : ∑ x, p x = 1) : IsProbVec p :=
  ⟨hJ.left_nonneg, h1⟩

/-- The second marginal of a coupling whose first marginal has total one is a
probability vector. -/
theorem isProbVec_right (hJ : IsCoupling p q J) (h1 : ∑ x, p x = 1) : IsProbVec q :=
  ⟨hJ.right_nonneg, hJ.sum_eq.symm.trans h1⟩

end IsCoupling

end Cone

section Topology

/-- The couplings of `p` and `q` form a convex set. -/
theorem convex_setOf_isCoupling (p : X → ℝ) (q : Y → ℝ) :
    Convex ℝ {J : X → Y → ℝ | IsCoupling p q J} := by
  intro J hJ K hK a b ha hb hab
  show IsCoupling p q (a • J + b • K)
  have h := IsCoupling.mix hJ hK ha hb hab
  convert h using 1

/-- The couplings of `p` and `q` form a closed set. -/
theorem isClosed_setOf_isCoupling (p : X → ℝ) (q : Y → ℝ) :
    IsClosed {J : X → Y → ℝ | IsCoupling p q J} := by
  have eq : {J : X → Y → ℝ | IsCoupling p q J} =
      (⋂ x, ⋂ y, {J : X → Y → ℝ | 0 ≤ J x y}) ∩ (⋂ x, {J : X → Y → ℝ | ∑ y, J x y = p x}) ∩
        (⋂ y, {J : X → Y → ℝ | ∑ x, J x y = q y}) := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg, h.row⟩, h.col⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [eq]
  exact ((isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const)

/-- Every coupling of `p` and `q` lies in the box `0 ≤ J x y ≤ p x`. -/
theorem setOf_isCoupling_subset_Icc (p : X → ℝ) (q : Y → ℝ) :
    {J : X → Y → ℝ | IsCoupling p q J} ⊆ Set.Icc (fun _ _ => 0) (fun x _ => p x) :=
  fun _ h => ⟨h.nonneg, fun x y => h.le_left x y⟩

/-- The couplings of `p` and `q` form a compact set. -/
theorem isCompact_setOf_isCoupling (p : X → ℝ) (q : Y → ℝ) :
    IsCompact {J : X → Y → ℝ | IsCoupling p q J} :=
  isCompact_Icc.of_isClosed_subset (isClosed_setOf_isCoupling p q)
    (setOf_isCoupling_subset_Icc p q)

/-- Two finite masses admit a coupling exactly when both are nonnegative with equal
totals. -/
theorem setOf_isCoupling_nonempty_iff {p : X → ℝ} {q : Y → ℝ} :
    {J : X → Y → ℝ | IsCoupling p q J}.Nonempty ↔
      (∀ x, 0 ≤ p x) ∧ (∀ y, 0 ≤ q y) ∧ ∑ x, p x = ∑ y, q y :=
  ⟨fun ⟨_, hJ⟩ => ⟨hJ.left_nonneg, hJ.right_nonneg, hJ.sum_eq⟩,
    fun ⟨hp, hq, m⟩ => exists_coupling hp hq m⟩

end Topology

section Tables

/-- The independent table, normalised by the common total `m ≠ 0`, couples two
nonnegative masses of total `m`. -/
theorem isCoupling_mul_div {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (mass : ∑ x, p x = ∑ y, q y) (h0 : ∑ x, p x ≠ 0) :
    IsCoupling p q (fun x y => p x * q y / ∑ i, p i) where
  nonneg x y := div_nonneg (mul_nonneg (hp x) (hq y)) (Finset.sum_nonneg fun i _ => hp i)
  row x := by rw [← Finset.sum_div, ← Finset.mul_sum, ← mass, mul_div_cancel_right₀ _ h0]
  col y := by rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ h0]

variable [DecidableEq X]

/-- The diagonal table of a nonnegative mass couples it with itself. -/
theorem isCoupling_diag {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    IsCoupling p p (fun x y => if x = y then p x else 0) where
  nonneg x y := by split <;> simp [hp]
  row x := by simp
  col y := by simp

/-- The diagonal table has no mass off the diagonal. -/
@[simp] theorem disagreement_diag (p : X → ℝ) :
    disagreement (fun x y => if x = y then p x else 0) = 0 := by
  unfold disagreement
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = j <;> simp [h]

theorem disagreement_nonneg {J : X → X → ℝ} (hJ : ∀ x y, 0 ≤ J x y) : 0 ≤ disagreement J :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> simp [hJ]

/-- A coupling has zero disagreement exactly when it is the diagonal table of its
first marginal; both marginals are then equal. -/
theorem IsCoupling.disagreement_eq_zero_iff {p q : X → ℝ} {J : X → X → ℝ}
    (hJ : IsCoupling p q J) :
    disagreement J = 0 ↔ p = q ∧ J = fun x y => if x = y then p x else 0 := by
  constructor
  · intro h0
    have off : ∀ x y, x ≠ y → J x y = 0 := by
      intro x y hxy
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
        split <;> simp [hJ.nonneg])).mp h0 x (Finset.mem_univ x)
      have hcell := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        split <;> simp [hJ.nonneg])).mp hrow y (Finset.mem_univ y)
      simpa [hxy] using hcell
    have diagRow : ∀ x, J x x = p x := fun x => by
      rw [← hJ.row x, Finset.sum_eq_single x (fun y _ hy => off x y (Ne.symm hy)) (by simp)]
    have diagCol : ∀ x, J x x = q x := fun x => by
      rw [← hJ.col x, Finset.sum_eq_single x (fun y _ hy => off y x hy) (by simp)]
    refine ⟨funext fun x => (diagRow x).symm.trans (diagCol x), funext fun x => funext fun y => ?_⟩
    by_cases h : x = y
    · subst h; simp [diagRow]
    · simp [h, off x y h]
  · rintro ⟨-, rfl⟩
    exact disagreement_diag p

end Tables

section Disintegration

variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

/-- Every coupling with first marginal `p` is the joint table of `p` with a
row-stochastic kernel, and its second marginal is the output law of that kernel.
Rows of positive mass are the conditional laws `J x · / p x`; a row of zero mass is
the point mass at `fill x`. -/
theorem IsCoupling.exists_isRowStochastic_jointMass_of_fill (hJ : IsCoupling p q J)
    (fill : X → Y) :
    ∃ K : X → Y → ℝ, IsRowStochastic K ∧ J = jointMass p K ∧ q = mixRows p K ∧
      ∀ x, p x ≠ 0 → ∀ y, K x y = J x y / p x := by
  classical
  let K : X → Y → ℝ := fun x y =>
    if p x = 0 then (if y = fill x then 1 else 0) else J x y / p x
  have hK : IsRowStochastic K := by
    refine IsRowStochastic.mk (fun x y => ?_) (fun x => ?_)
    · by_cases h : p x = 0
      · simp only [K, h, ite_true]; split <;> norm_num
      · simp only [K, h, ite_false]; exact div_nonneg (hJ.nonneg x y) (hJ.left_nonneg x)
    · by_cases h : p x = 0
      · simp [K, h]
      · simp only [K, h, ite_false]; rw [← Finset.sum_div, hJ.row, div_self h]
  have hJK : J = jointMass p K := by
    funext x y
    by_cases h : p x = 0
    · have hle := hJ.le_left x y
      rw [h] at hle
      simp only [jointMass, h, zero_mul]
      exact le_antisymm hle (hJ.nonneg x y)
    · simp only [jointMass, K, h, ite_false]
      field_simp
  refine ⟨K, hK, hJK, ?_, fun x hx y => by simp only [K, hx, ite_false]⟩
  funext y
  rw [← hJ.col y, hJK]
  rfl

/-- Every coupling with first marginal `p` is the joint table of `p` with a
row-stochastic kernel, and its second marginal is the output law of that kernel. -/
theorem IsCoupling.exists_isRowStochastic_jointMass [Nonempty Y] (hJ : IsCoupling p q J) :
    ∃ K : X → Y → ℝ, IsRowStochastic K ∧ J = jointMass p K ∧ q = mixRows p K := by
  obtain ⟨K, hK, hJK, hq, -⟩ := hJ.exists_isRowStochastic_jointMass_of_fill
    (fun _ => Classical.arbitrary Y)
  exact ⟨K, hK, hJK, hq⟩

/-- Disintegration: on a nonempty column type, `J` couples a nonnegative `p` with
`q` exactly when `J` is the joint table of `p` with a row-stochastic kernel whose
output law is `q`. -/
theorem isCoupling_iff_exists_isRowStochastic [Nonempty Y] (hp : ∀ x, 0 ≤ p x) :
    IsCoupling p q J ↔ ∃ K : X → Y → ℝ, IsRowStochastic K ∧ J = jointMass p K ∧ q = mixRows p K :=
  ⟨fun hJ => hJ.exists_isRowStochastic_jointMass, by
    rintro ⟨K, hK, rfl, rfl⟩
    exact isCoupling_jointMass hp hK⟩

/-- Scaling by a positive constant is a bijection between the couplings of `p` and
`q` and the couplings of `c • p` and `c • q`. -/
theorem isCoupling_smul_iff {c : ℝ} (hc : 0 < c) :
    IsCoupling (c • p) (c • q) (c • J) ↔ IsCoupling p q J := by
  refine ⟨fun h => ?_, fun h => h.smul hc.le⟩
  have h' := h.smul (inv_nonneg.mpr hc.le)
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h'

/-- A coupling of `c • p` and `c • q` with `c > 0` is `c` times a coupling of `p`
and `q`. -/
theorem IsCoupling.exists_eq_smul {c : ℝ} (hc : 0 < c) {L : X → Y → ℝ}
    (hL : IsCoupling (c • p) (c • q) L) : ∃ K, IsCoupling p q K ∧ L = c • K := by
  refine ⟨c⁻¹ • L, ?_, by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
  rw [← isCoupling_smul_iff hc, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  exact hL

end Disintegration

section Family

/-- `J h g` couples `p h` with `q g` for every pair of indices. For token kernels
indexed by histories this is a stepwise coupling of the two kernels. -/
def IsCouplingFamily {H G : Type*} (p : H → X → ℝ) (q : G → Y → ℝ)
    (J : H → G → X → Y → ℝ) : Prop :=
  ∀ h g, IsCoupling (p h) (q g) (J h g)

theorem isCouplingFamily_iff {H G : Type*} {p : H → X → ℝ} {q : G → Y → ℝ}
    {J : H → G → X → Y → ℝ} : IsCouplingFamily p q J ↔ ∀ h g, IsCoupling (p h) (q g) (J h g) :=
  Iff.rfl

/-- Two row-stochastic families admit a coupling family. -/
theorem exists_isCouplingFamily {H G : Type*} {p : H → X → ℝ} {q : G → Y → ℝ}
    (hp : IsRowStochastic p) (hq : IsRowStochastic q) :
    ∃ J : H → G → X → Y → ℝ, IsCouplingFamily p q J := by
  have pick (h : H) (g : G) := exists_coupling (hp.nonneg h) (hq.nonneg g)
    ((hp.sum_eq_one h).trans (hq.sum_eq_one g).symm)
  choose J hJ using pick
  exact ⟨J, hJ⟩

end Family

section Push

/-- The image of a probability vector under any map is a probability vector. -/
theorem isProbVec_pushMass {A : Type*} [Fintype A] [DecidableEq A] (f : X → A) {p : X → ℝ}
    (hp : IsProbVec p) : IsProbVec (pushMass f p) :=
  ⟨pushMass_nonneg f hp.nonneg, (pushMass_sum f p).trans hp.sum_eq_one⟩

variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

/-- Read as a law on `X × Y`, a coupling has first coordinate law `p`. -/
theorem IsCoupling.pushMass_fst [DecidableEq X] (hJ : IsCoupling p q J) :
    pushMass Prod.fst (Function.uncurry J) = p := by
  funext a
  simp only [pushMass, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp [hJ.row]

/-- Read as a law on `X × Y`, a coupling has second coordinate law `q`. -/
theorem IsCoupling.pushMass_snd [DecidableEq Y] (hJ : IsCoupling p q J) :
    pushMass Prod.snd (Function.uncurry J) = q := by
  funext b
  simp only [pushMass, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [Finset.sum_comm, Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp [hJ.col]

/-- A coupling puts no mass in a row whose marginal mass is zero. -/
theorem IsCoupling.eq_zero_of_left_eq_zero (hJ : IsCoupling p q J) {x : X} (hx : p x = 0)
    (y : Y) : J x y = 0 :=
  le_antisymm (hx ▸ hJ.le_left x y) (hJ.nonneg x y)

/-- A coupling puts no mass in a column whose marginal mass is zero. -/
theorem IsCoupling.eq_zero_of_right_eq_zero (hJ : IsCoupling p q J) {y : Y} (hy : q y = 0)
    (x : X) : J x y = 0 :=
  le_antisymm (hy ▸ hJ.le_right x y) (hJ.nonneg x y)

end Push

end RankingsWithoutFrequencies.Foundations.Probability
