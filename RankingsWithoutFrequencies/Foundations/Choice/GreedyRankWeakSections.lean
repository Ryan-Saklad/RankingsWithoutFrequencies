module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

/-! # A weighted count of sections of a finite set family

A family indexed by Z may have repeated members. If every U contains
at least |U|−1 of the sets, the reciprocal weights 1/(|S|+1) have a
lower bound. For a family containing the empty set, average over all
subsets U with weights proportional to 2^|U|. Without an empty set,
singletons and the pairs they miss already give the bound.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakSections

open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I]

omit [DecidableEq I] in
/-- Total weight of subsets obtained by giving each included element
weight two and each excluded element weight one. -/
theorem subset_weight (L : Finset I) :
    ∑ U ∈ L.powerset, (2 : ℚ)^U.card = 3^L.card := by
  simpa [show (2 : ℚ)+1=3 by norm_num] using (prod_add_one (s := L) (f := fun _ => (2 : ℚ))).symm

/-- Total weight of subsets containing a given set. -/
theorem superset_weight {L S : Finset I} (sub : S ⊆ L) :
    (∑ U ∈ L.powerset, if S ⊆ U then (2 : ℚ)^U.card else 0) =
      3^L.card * ((2 : ℚ)/3)^S.card := by
  rw [← sum_filter]
  calc
    _ = ∑ T ∈ (L \ S).powerset, (2 : ℚ)^(T.card + S.card) := by
      refine sum_bij' (fun U _ => U \ S) (fun T _ => T ∪ S) ?_ ?_ ?_ ?_ ?_
      · intro U hU
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hU).1)
          (Subset.refl _))
      · intro T hT
        exact mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset ((mem_powerset.mp hT).trans sdiff_subset) sub),subset_union_right⟩
      · exact fun U hU => sdiff_union_of_subset (mem_filter.mp hU).2
      · intro T hT
        have ts := mem_powerset.mp hT
        ext i
        simp only [mem_sdiff,mem_union]
        exact ⟨fun e => e.1.resolve_right e.2,fun hi => ⟨.inl hi,(mem_sdiff.mp (ts hi)).2⟩⟩
      · intro U hU
        rw [card_sdiff_add_card_eq_card (mem_filter.mp hU).2]
    _ = _ := by
      simp_rw [pow_add,← sum_mul,subset_weight]
      conv_rhs => rw [← card_sdiff_add_card_eq_card sub,pow_add,div_pow]
      field_simp

/-- Counting contained members in two orders, including multiplicities. -/
theorem contained_weight (L : Finset I) (Z : Finset X) (S : X → Finset I)
    (sub : ∀ z ∈ Z, S z ⊆ L) :
    (∑ U ∈ L.powerset, (2 : ℚ)^U.card * (Z.filter fun z => S z ⊆ U).card) =
      3^L.card * ∑ z ∈ Z, ((2 : ℚ)/3)^(S z).card := by
  calc
    _ = ∑ U ∈ L.powerset, ∑ z ∈ Z, if S z ⊆ U then (2 : ℚ)^U.card else 0 := by
      refine sum_congr rfl fun U _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun z hz => superset_weight (sub z hz)

/-- The expected number of sets contained in a random subset including
each index independently with probability two thirds. -/
theorem contained_average (L : Finset I) (Z : Finset X) (S : X → Finset I)
    (sub : ∀ z ∈ Z, S z ⊆ L)
    (many : ∀ U ⊆ L, U.card ≤ (Z.filter fun z => S z ⊆ U).card + 1) :
    (2 : ℚ)/3*L.card ≤ (∑ z ∈ Z, ((2 : ℚ)/3)^(S z).card) + 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < (3 : ℚ)^L.card by positivity)
  have left := contained_weight L L (fun i => {i}) (fun i hi => singleton_subset_iff.mpr hi)
  have filt (U : Finset I) (hU : U ∈ L.powerset) : (L.filter fun i => {i} ⊆ U) = U := by
    ext i
    simp only [mem_filter,singleton_subset_iff]
    exact ⟨And.right,fun hi => ⟨mem_powerset.mp hU hi,hi⟩⟩
  simp only [card_singleton,pow_one,sum_const,nsmul_eq_mul] at left
  rw [mul_comm ((2 : ℚ)/3), ← left,mul_add,← contained_weight L Z S sub,
    mul_one,← subset_weight L,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  rw [filt U hU]
  have num : (U.card : ℚ) ≤ (Z.filter fun z => S z ⊆ U).card + (1 : ℚ) := by
    exact_mod_cast many U (mem_powerset.mp hU)
  simpa [mul_add] using mul_le_mul_of_nonneg_left num
    (show 0 ≤ (2 : ℚ)^U.card by positivity)

/-- Multiplying the inclusion probability by the section size plus one
gives at most four thirds. The empty section saves a further third. -/
theorem section_probability (m : ℕ) :
    3*((2 : ℚ)/3)^m + (if m = 0 then 1 else 0) ≤ 4/(m+1 : ℚ) := by
  cases m with
  | zero => norm_num
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, add_zero]
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      refine (mul_assoc _ _ _).symm.le.trans
        ((mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℚ) ≤ 2/3)).trans ?_)
      push_cast
      field_simp
      linarith [(Nat.cast_nonneg (α := ℚ) m)]

/-- A family containing an empty member satisfies the lower bound
by averaging, with every occurrence of the empty set counted. -/
theorem empty_section (L : Finset I) (Z : Finset X) (S : X → Finset I)
    (sub : ∀ z ∈ Z, S z ⊆ L)
    (many : ∀ U ⊆ L, U.card ≤ (Z.filter fun z => S z ⊆ U).card + 1)
    (one : ∃ z ∈ Z, S z = ∅) :
    3*(L.card : ℚ) ≤ (∑ z ∈ Z, (6 : ℚ)/((S z).card+1)) + 4 := by
  have avg := contained_average L Z S sub many
  obtain ⟨z,hz,ez⟩ := one
  have pos : (1 : ℚ) ≤ (Z.filter fun x => (S x).card = 0).card := by
    exact_mod_cast (show 1 ≤ (Z.filter fun x => (S x).card = 0).card from
      card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,card_eq_zero.mpr ez⟩⟩)
  have bd : (∑ x ∈ Z, (9*((2 : ℚ)/3)^(S x).card +
      (if (S x).card = 0 then 3 else 0))) ≤
      2 * ∑ x ∈ Z, (6 : ℚ)/((S x).card+1) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := section_probability (S x).card
    rw [div_eq_mul_inv 4] at h
    rw [div_eq_mul_inv 6]
    split_ifs at h ⊢ <;> linarith only [h]
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at bd
  linarith

/-- If no set is empty, every pair whose two singleton subsets are
absent must itself occur. Count those pairs and the singletons once each. -/
theorem nonempty_section (L : Finset I) (Z : Finset X) (S : X → Finset I)
    (many : ∀ U ⊆ L, U.card ≤ (Z.filter fun z => S z ⊆ U).card + 1)
    (none : ¬ ∃ z ∈ Z, S z = ∅) :
    3*(L.card : ℚ) ≤ (∑ z ∈ Z, (6 : ℚ)/((S z).card+1)) + 4 := by
  let F := L.filter fun i => ({i} : Finset I) ∈ Z.image S
  let R := L \ F
  let pairs := R.powersetCard 2
  let singles := F.image (fun i => ({i} : Finset I))
  have rs : R ⊆ L := sdiff_subset
  have occurs : pairs ⊆ Z.image S := by
    intro U hu
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hu
    have h := many U (sub.trans rs)
    obtain ⟨z,hz⟩ := card_pos.mp
      (show 0 < (Z.filter fun z => S z ⊆ U).card by omega)
    obtain ⟨hz,s⟩ := mem_filter.mp hz
    refine mem_image.mpr ⟨z,hz,eq_of_subset_of_card_le s ?_⟩
    have pos := card_pos.mpr (ne_empty_iff_nonempty.mp fun e => none ⟨z,hz,e⟩)
    by_contra! small
    obtain ⟨i,e⟩ := card_eq_one.mp (show (S z).card = 1 by omega)
    have hi := mem_sdiff.mp (sub (s (show i ∈ S z by simp [e])))
    exact hi.2 (mem_filter.mpr ⟨hi.1,mem_image.mpr ⟨z,hz,e⟩⟩)
  have single : singles ⊆ Z.image S := by
    intro U hU
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    exact (mem_filter.mp hi).2
  have away : Disjoint singles pairs := by
    refine disjoint_left.mpr ?_
    intro U hU hV
    obtain ⟨i,_,rfl⟩ := mem_image.mp hU
    have two := (mem_powersetCard.mp hV).2
    simp at two
  let f := fun U : Finset I => (6 : ℚ)/(U.card+1)
  have pos (U : Finset I) : 0 ≤ f U := by unfold f; positivity
  have cost : (∑ U ∈ singles ∪ pairs, f U) ≤ ∑ z ∈ Z, f (S z) :=
    (sum_le_sum_of_subset_of_nonneg (union_subset single occurs)
      (fun U _ _ => pos U)).trans (sum_image_le_of_nonneg fun U _ => pos U)
  have first : ∑ U ∈ singles, f U = 3*(F.card : ℚ) := by
    unfold singles
    rw [sum_image (by intro i _ j _ e; simpa using e)]
    norm_num [f,mul_comm]
  have second : ∑ U ∈ pairs, f U = 2*(R.card.choose 2 : ℚ) := by
    have h (U) (hU : U ∈ pairs) : f U = 2 := by
      unfold f
      rw [(mem_powersetCard.mp hU).2]
      norm_num
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]
    simp [pairs]
  rw [sum_union away, first, second] at cost
  have count : (R.card : ℚ) + F.card = L.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show F ⊆ L from filter_subset _ _)
  have choose : 2*(R.card.choose 2 : ℚ) + R.card = R.card * (R.card : ℚ) := by
    suffices 2*R.card.choose 2 + R.card = R.card * R.card by exact_mod_cast this
    rw [Nat.two_mul_choose_two]
    cases R.card <;> simp
    ring
  change 3*(L.card : ℚ) ≤ (∑ z ∈ Z, f (S z)) + 4
  nlinarith [sq_nonneg ((R.card : ℚ)-2)]

/-- A multiset of sections containing at least |U|−1 members in every U
has reciprocal weight at least |L|/2−2/3. -/
theorem section_bound (L : Finset I) (Z : Finset X) (S : X → Finset I)
    (sub : ∀ z ∈ Z, S z ⊆ L)
    (many : ∀ U ⊆ L, U.card ≤ (Z.filter fun z => S z ⊆ U).card + 1) :
    3*(L.card : ℚ) ≤ (∑ z ∈ Z, (6 : ℚ)/((S z).card+1)) + 4 := by
  by_cases one : ∃ z ∈ Z, S z = ∅
  · exact empty_section L Z S sub many one
  · exact nonempty_section L Z S many one

end RankingsWithoutFrequencies.Foundations.Choice.WeakSections
