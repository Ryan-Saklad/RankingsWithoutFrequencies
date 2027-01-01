module

public import RankingsWithoutFrequencies.Foundations.Choice.ArgmaxCore
public import RankingsWithoutFrequencies.Foundations.Choice.Winners

@[expose] public section

/-!
# The library argmax and winner predicates

Connects `ArgmaxCore` (`maxima` and `chooseMax`) with `WeakWinner` and `StrictWinner`.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

noncomputable section

variable {V : Type*} [Fintype V] [Nonempty V]

omit [Fintype V] [Nonempty V] in
theorem mem_maxima {s : V → ℝ} {i : V} : i ∈ maxima s ↔ WeakWinner s i := Iff.rfl

theorem chooseMax_weakWinner (s : V → ℝ) : WeakWinner s (chooseMax s) := chooseMax_max s

/-- The argmax is the strict winner whenever there is one. -/
theorem chooseMax_eq_of_strictWinner {s : V → ℝ} {i : V} (h : _root_.RankingsWithoutFrequencies.Foundations.Choice.StrictWinner s i) :
    chooseMax s = i :=
  (h.weakWinner_iff _).mp (chooseMax_weakWinner s)

theorem strictWinner_chooseMax_iff {s : V → ℝ} :
    _root_.RankingsWithoutFrequencies.Foundations.Choice.StrictWinner s (chooseMax s) ↔ ∀ j, j ≠ chooseMax s → s j < s (chooseMax s) := Iff.rfl

end

end RankingsWithoutFrequencies.Foundations.Choice
