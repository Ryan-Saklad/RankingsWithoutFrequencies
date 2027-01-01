module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbes
public import RankingsWithoutFrequencies.Foundations.Choice.Argmax
public import RankingsWithoutFrequencies.Foundations.Choice.Softmax
import Mathlib.Tactic

@[expose] public section

/-! # The ranking of a score vector without ties

Distinct keys in any linear order sort the alternatives, and the sorted order is a ranking
(`exists_rank_of_injective_keys`), the only one by `rank_eq_of_comparisons`. For a real score
vector with no two equal entries this is a ranking in the sense of `rankMenuChoice`
(`exists_rank_of_injective_scores`). On every menu the top-ranked alternative is the strict
winner of the scores on that menu, which is the argmax of the masked softmax
(`chooseMax_maskedSoftmax_eq_rankMenuChoice`). A deterministic argmax choice from every menu
is therefore the choice of one ranking.

Exact real arithmetic. Both statements depend on the scores having no exact tie: with a
tie the argmax of a menu containing both tied alternatives is fixed by the selector
`chooseMax` and not by the scores.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Sorting by distinct keys.** An injective map into any linear order has a ranking with
the same order: a larger key is a higher rank. -/
theorem exists_rank_of_injective_keys {A : Type*} [LinearOrder A] (f : V → A)
    (strict : Function.Injective f) : ∃ r : Equiv.Perm V, ∀ i j, r i ≤ r j ↔ f i ≤ f j := by
  let k : PLift V → A := fun i => f i.down
  have injective : Function.Injective k := fun i j equal =>
    Equiv.plift.injective (strict equal)
  let ord : LinearOrder (PLift V) := LinearOrder.lift' k injective
  let e := Fintype.orderIsoFinOfCardEq (PLift V) (Fintype.card_plift V)
  let g := Fintype.orderIsoFinOfCardEq V rfl
  refine ⟨Equiv.plift.symm.trans (e.symm.toEquiv.trans g.toEquiv), fun i j => ?_⟩
  exact g.le_iff_le.trans e.symm.le_iff_le

/-- A score vector with no ties has a ranking with the same order: a higher score is a
higher rank. -/
theorem exists_rank_of_injective_scores (s : V → ℝ) (strict : Function.Injective s) :
    ∃ r : Equiv.Perm V, ∀ i j, r i ≤ r j ↔ s i ≤ s j :=
  exists_rank_of_injective_keys s strict

/-- Every ranking is the order of some score vector, for instance of the ranks
themselves. -/
theorem exists_scores_of_rank (r : Equiv.Perm V) :
    ∃ s : V → ℝ, ∀ i j, r i ≤ r j ↔ s i ≤ s j := by
  let g := Fintype.orderIsoFinOfCardEq V rfl
  refine ⟨fun i => ((g.symm (r i) : ℕ) : ℝ), fun i j => ?_⟩
  rw [Nat.cast_le, Fin.val_fin_le, g.symm.le_iff_le]

omit [Fintype V] in
/-- A ranking with the order of the scores has no tied scores. -/
theorem injective_scores_of_rank {s : V → ℝ} {r : Equiv.Perm V}
    (order : ∀ i j, r i ≤ r j ↔ s i ≤ s j) : Function.Injective s := fun i j equal =>
  r.injective (le_antisymm ((order i j).2 equal.le) ((order j i).2 equal.ge))

omit [Fintype V] in
/-- The order of a score vector survives every change smaller than half its smallest gap:
if any two scores differ by more than `2ε`, a ranking with the order of `s` has the order
of every score vector within `ε` of `s` in each coordinate. The absence of ties is
therefore an open condition on the scores. -/
theorem rank_order_of_close {s t : V → ℝ} {r : Equiv.Perm V} {ε : ℝ}
    (order : ∀ i j, r i ≤ r j ↔ s i ≤ s j) (gap : ∀ i j, i ≠ j → 2 * ε < |s i - s j|)
    (close : ∀ i, |t i - s i| ≤ ε) (i j : V) : r i ≤ r j ↔ t i ≤ t j := by
  rw [order]
  rcases eq_or_ne i j with rfl | ne
  · simp
  have hi := abs_le.1 (close i)
  have hj := abs_le.1 (close j)
  rcases lt_abs.1 (gap i j ne) with h | h
  · exact ⟨fun le => by linarith, fun le => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- On every menu the argmax of the masked softmax of the scores is the top-ranked
alternative of a ranking with the order of the scores. -/
theorem chooseMax_maskedSoftmax_eq_rankMenuChoice [Nonempty V] (s : V → ℝ)
    (r : Equiv.Perm V) (order : ∀ i j, r i ≤ r j ↔ s i ≤ s j) (S : RankMenu V) :
    chooseMax (maskedSoftmax S.1 s) = rankMenuChoice r S := by
  have member := rankMenuChoice_mem r S
  have win := (rankMenuChoice_wins r S).2
  apply chooseMax_eq_of_strictWinner
  intro j ne
  by_cases hj : j ∈ S.1
  · have le : s j ≤ s (rankMenuChoice r S) := (order _ _).1 (win j (Finset.mem_coe.2 hj))
    have lt : s j < s (rankMenuChoice r S) :=
      lt_of_le_of_ne le fun equal => ne (injective_scores_of_rank order equal)
    rw [maskedSoftmax_of_mem s hj, maskedSoftmax_of_mem s member]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 lt) (maskedSoftmax_denom_pos s S.2)
  · rw [maskedSoftmax_of_not_mem s hj]
    exact (maskedSoftmax_pos_iff s S.2 _).2 member

end RankingsWithoutFrequencies.Foundations.Choice
