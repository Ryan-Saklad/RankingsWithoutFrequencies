module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeStatement
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Field.Defs

/-! # A ranking from each slope and a permutation at each intercept

The first rank coordinate is the intercept. It identifies the slope from
the ranks on any row of nonzero abscissa. A comparison can vary only for
a slope that puts its two names at equal intercepts.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankSlope

open Equiv

variable {F B D V : Type*} [Field F] (u : B ↪ F)

/-- The intercept of the line of slope x through a. -/
def intercept (x : F) (a : F ×ₗ B) : F :=
  (ofLex a).1 - u (ofLex a).2 * x

/-- On the occupied grid, sort by intercept and then by the order for that intercept. -/
def grid (x : F) (p : F → Perm B) : Perm (F ×ₗ B) where
  toFun a := toLex (intercept u x a, p (intercept u x a) (ofLex a).2)
  invFun z :=
    let i := (p (ofLex z).1).symm (ofLex z).2
    toLex ((ofLex z).1 + u i * x,i)
  left_inv a := by simp [intercept]
  right_inv z := by simp [intercept]

variable [LinearOrder F] [LinearOrder B] [LinearOrder D] [LinearOrder V]
  (e : ((F ×ₗ B) ⊕ₗ D) ≃o V)

/-- Sort the grid by intercept and then by the chosen permutation of rows.
The names in the other summand keep their ranks. -/
def board (x : F) (p : F → Perm B) : Perm V :=
  e.toEquiv.permCongr (toLex.permCongr ((grid u x p).sumCongr (Equiv.refl D)))

/-- Observing all ranks identifies both slope and every within-block permutation. -/
theorem board_injective (nz : ∃ i, u i ≠ 0) {x y : F} {p q : F → Perm B}
    (same : board u e x p = board u e y q) : x = y ∧ p = q := by
  have raw := toLex.permCongr.injective (e.toEquiv.permCongr.injective same)
  have agree (a : F ×ₗ B) : grid u x p a = grid u y q a :=
    Sum.inl.inj (congrArg (fun r : Perm ((F ×ₗ B) ⊕ D) => r (Sum.inl a)) raw)
  obtain ⟨i,hi⟩ := nz
  have slopes := congrArg (fun z => (ofLex z).1) (agree (toLex (0,i)))
  have eq : x = y := by
    have h : 0 - u i * x = 0 - u i * y := slopes
    exact mul_left_cancel₀ hi (sub_right_inj.mp h)
  subst y
  refine ⟨rfl,?_⟩
  funext z
  apply Equiv.ext
  intro a
  have entries := congrArg (fun w => (ofLex w).2) (agree (toLex (z+u a*x,a)))
  simpa [grid,intercept] using entries

private theorem same_intercept {x : F} {p q : F → Perm B} {a b : F ×ₗ B}
    (changed : ¬ (grid u x p a ≤ grid u x p b ↔ grid u x q a ≤ grid u x q b)) :
    a ≠ b ∧ intercept u x a = intercept u x b := by
  constructor
  · rintro rfl
    simp at changed
  · by_contra ne
    apply changed
    simp [grid,Prod.Lex.toLex_le_toLex',ne]

omit [LinearOrder F] [LinearOrder B] in
private theorem slope_unique {x y : F} {a b : F ×ₗ B} (ne : a ≠ b)
    (first : intercept u x a = intercept u x b)
    (second : intercept u y a = intercept u y b) : x = y := by
  unfold intercept at first second
  have prod : (u (ofLex a).2 - u (ofLex b).2) * (x-y) = 0 := by
    linear_combination second - first
  rcases mul_eq_zero.mp prod with eq|eq
  · have row := u.injective (sub_eq_zero.mp eq)
    rw [row] at first
    exact (ne (ofLex.injective (Prod.ext (sub_left_inj.mp first) row))).elim
  · exact sub_eq_zero.mp eq

private theorem read_bit (x : F) (p : F → Perm B) (a b : V) :
    rankComparisonBit (board u e x p) (a,b) =
      decide (toLex (Sum.map (grid u x p) id (ofLex (e.symm a))) ≤
        toLex (Sum.map (grid u x p) id (ofLex (e.symm b)))) := by
  rw [rankComparisonBit,decide_eq_decide]
  exact e.le_iff_le

/-- A test whose answer varies with the ordering inside the blocks has a
unique possible slope, including comparisons involving the extra names. -/
theorem board_unique {x y : F} {p p' q q' : F → Perm B} (i : V × V)
    (first : rankComparisonBit (board u e x p) i ≠ rankComparisonBit (board u e x p') i)
    (second : rankComparisonBit (board u e y q) i ≠ rankComparisonBit (board u e y q') i) :
    x = y := by
  obtain ⟨a,b⟩ := i
  simp only [read_bit,ne_eq,decide_eq_decide] at first second
  generalize ofLex (e.symm a) = a' at first second
  generalize ofLex (e.symm b) = b' at first second
  cases a' <;> cases b' <;>
    simp only [Sum.map_inl,Sum.map_inr,Sum.Lex.inl_le_inl_iff,Sum.Lex.inl_le_inr,
      Sum.Lex.not_inr_le_inl,iff_self,not_true_eq_false] at first second
  · obtain ⟨ne,h⟩ := same_intercept u first
    exact slope_unique u ne h (same_intercept u second).2

end RankingsWithoutFrequencies.Foundations.Choice.RankSlope
