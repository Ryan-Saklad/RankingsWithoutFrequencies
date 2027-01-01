module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankIdentifyParityStatement
import Mathlib.Tactic

@[expose] public section

/-! # Parity moments of binary menu responses -/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPairParity

open Finset RankPanel.Cube RankBlocks
open RankingsWithoutFrequencies.Foundations.Probability RankingsWithoutFrequencies.Foundations.Decision
open scoped Classical

variable {I : Type*}

/-- Product of signs on a set of binary comparisons. -/
def signs (S : Finset I) (x : I → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

theorem signs_sq (S : Finset I) (x : I → Bool) : (signs S x)^2 = 1 := by
  simp [signs, ← prod_pow, boolSign_sq]

variable [Fintype I]

theorem signs_compl [DecidableEq I] (S : Finset I) (x : I → Bool) :
    signs S x = signs univ x * signs Sᶜ x := by
  have split : signs S x * signs Sᶜ x = signs univ x := prod_mul_prod_compl _ _
  rw [← split, mul_assoc, ← sq, signs_sq, mul_one]

/-- The signs on complements of singletons are precisely the omitted-coordinate
characters of the binary comparison panel. -/
theorem signs_erase [DecidableEq I] (i : I) (x : I → Bool) :
    signs (univ.erase i) x = character i x := rfl

private theorem kernel (x y : I → Bool) :
    (∑ S ∈ (univ : Finset I).powerset, signs S x * signs S y) =
      if y = x then (2:ℝ)^(Fintype.card I) else 0 := by
  simp only [signs, ← prod_mul_distrib, ← prod_one_add]
  by_cases h : y = x
  · subst y
    simp [one_add_one_eq_two]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ i)
  cases a : x i <;> cases b : y i <;> simp [a,b] at hi ⊢

/-- Binary mixed moments determine the entire answer distribution. -/
theorem push_eq_of_signs [DecidableEq I] {X : Type*} [Fintype X] (g : X → I → Bool) (p q : X → ℝ)
    (agree : ∀ S : Finset I, expectation p (fun r => signs S (g r)) =
      expectation q (fun r => signs S (g r))) : pushMass g p = pushMass g q := by
  funext x
  have inversion (w : X → ℝ) :
      (∑ S ∈ (univ : Finset I).powerset, signs S x * expectation w (fun r => signs S (g r))) =
        pushMass g w x * (2:ℝ)^(Fintype.card I) := by
    simp only [expectation, mul_sum, pushMass, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [mul_left_comm (signs _ x) (w r), ← mul_sum, kernel]
    by_cases eq : g r = x <;> simp [eq]
  apply mul_right_cancel₀ (show (2:ℝ)^(Fintype.card I) ≠ 0 by positivity)
  rw [← inversion, ← inversion]
  exact sum_congr rfl fun S _ => by rw [agree]

variable [LinearOrder I] {k : ℕ} {p q : Ballot I → ℝ}

/-- The reports specify the joint law of any at most k designated comparison bits. -/
theorem read_subset (fit : SameRankReports k p q) (S : Finset I) (small : S.card ≤ k) :
    pushMass (fun r : Ballot I => fun i : S => answers r i) p =
      pushMass (fun r : Ballot I => fun i : S => answers r i) q := by
  funext x
  let a := (univ : Finset S).image (fun i => (menu (L := Bool) i.val, toLex (i.val, x i)))
  have ha : a.card ≤ k := card_image_le.trans (by simpa using small)
  have ev : simultaneousRankWinners ↑a = {r : Ballot I | (fun i : S => answers r i) = x} := by
    ext r
    constructor
    · intro h
      funext i
      exact congrArg (fun z => (ofLex z).2)
        (h (menu i.val) (toLex (i.val, x i)) (mem_image_of_mem _ (mem_univ i)))
    · rintro h S' v mem
      obtain ⟨i,_,pair⟩ := mem_image.mp mem
      cases pair
      have eq : answers r i.val = x i := congrFun h i
      exact ofLex.injective (Prod.ext ((mem_menu _ _).mp (rankMenuChoice_mem r _)) eq)
  have h := fit a ha
  rwa [ev, eventMass_fiber, eventMass_fiber] at h

/-- Every comparison sign moment through order k is observable from these reports. -/
theorem read_signs (fit : SameRankReports k p q) (S : Finset I) (small : S.card ≤ k) :
    expectation p (fun r => signs S (answers r)) =
      expectation q (fun r => signs S (answers r)) := by
  let g := fun r : Ballot I => fun i : S => answers r i
  let f := fun x : S → Bool => ∏ i : S, (boolSign (x i) : ℝ)
  have eq (w : Ballot I → ℝ) :
      expectation w (fun r => signs S (answers r)) = ∑ x, pushMass g w x * f x := by
    rw [pushMass_integral, expectation]
    exact sum_congr rfl fun r _ => congrArg (w r * ·) (prod_attach S
      (fun i => (boolSign (answers r i) : ℝ))).symm
  rw [eq, eq, show pushMass g p = pushMass g q from read_subset fit S small]

end RankingsWithoutFrequencies.Foundations.Choice.RankPairParity

end
