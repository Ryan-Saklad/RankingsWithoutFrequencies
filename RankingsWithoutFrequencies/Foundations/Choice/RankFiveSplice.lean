module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuPathSplice
public import RankingsWithoutFrequencies.Foundations.Choice.IntegralRankFlowStatement
import Mathlib.Tactic

@[expose] public section

/-! # Splicing two rankings at a shared edge -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem rankLowerSet_card_strict (r : Equiv.Perm V) {a b : V} (h : r a < r b) :
    (rankLowerSet r a).card < (rankLowerSet r b).card := by
  apply card_lt_card
  refine ⟨fun x hx => (mem_rankLowerSet _ _ _).mpr (((mem_rankLowerSet _ _ _).mp hx).trans h.le), ?_⟩
  intro sub
  exact h.not_ge ((mem_rankLowerSet _ _ _).mp (sub ((mem_rankLowerSet _ _ _).mpr le_rfl)))

/-- At a shared edge the two paths can exchange their upper segments.
The new path agrees with the first up to the common depth and with the
second from that depth on, including every unused edge at those depths. -/
theorem rankFiveSplice (r s : Equiv.Perm V) (i : V)
    (h : rankLowerSet r i = rankLowerSet s i) :
    ∃ t : Equiv.Perm V, ∀ (j : V) (A : Finset V),
      (A.card ≤ (rankLowerSet r i).card → rankPathEdge t j A = rankPathEdge r j A) ∧
      ((rankLowerSet r i).card ≤ A.card → rankPathEdge t j A = rankPathEdge s j A) := by
  have eq : r i = s i := rankCut_index_eq r s (r i) (s i) (by simpa [rankCut] using h)
  have cut : rankCut r (r i) = rankCut s (r i) := by
    calc
      rankCut r (r i) = rankCut s (s i) := by simpa [rankCut] using h
      _ = rankCut s (r i) := by rw [eq]
  refine ⟨rankSplice r s (r i) cut, fun j A => ?_⟩
  have same : r j ≤ r i ↔ s j ≤ s i := by
    rw [← mem_rankLowerSet, h, mem_rankLowerSet]
  unfold rankPathEdge
  rw [rankLowerSet_rankSplice]
  rcases lt_trichotomy (r j) (r i) with low | tie | high
  · rw [ite_eq_left low.le]
    refine ⟨fun _ => rfl, fun ha => ?_⟩
    have ls : s j < s i := lt_of_le_of_ne (same.mp low.le)
      (fun e => low.ne (congrArg r (s.injective e)))
    have hr : rankLowerSet r j ≠ A := ne_of_apply_ne card
      (ne_of_lt ((rankLowerSet_card_strict r low).trans_le ha))
    rw [h] at ha
    have hs : rankLowerSet s j ≠ A := ne_of_apply_ne card
      (ne_of_lt ((rankLowerSet_card_strict s ls).trans_le ha))
    simp [hr, hs]
  · have e := r.injective tie
    subst j
    simp [h]
  · rw [ite_eq_right high.not_ge]
    refine ⟨fun ha => ?_, fun _ => rfl⟩
    have hs' : s i < s j := lt_of_not_ge (mt same.mpr high.not_ge)
    have hr : rankLowerSet r j ≠ A := ne_of_apply_ne card
      (ne_of_gt (ha.trans_lt (rankLowerSet_card_strict r high)))
    rw [h] at ha
    have hs : rankLowerSet s j ≠ A := ne_of_apply_ne card
      (ne_of_gt (ha.trans_lt (rankLowerSet_card_strict s hs')))
    simp [hr, hs]

end RankingsWithoutFrequencies.Foundations.Choice
