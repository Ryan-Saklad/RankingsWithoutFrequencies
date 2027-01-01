module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinCost

@[expose] public section

/-! # Charging 21 pair queries per internal node and the extra queries of each leaf -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*} {w : X → I → Bool} {P : X → Prop}
    {W : Set (Finset X)} {E : Finset I} {t n u v : ℕ}

/-- The slot accounting index for children of size strictly above t/16.
The physical query width remains t. -/
def packingIndex (t : ℕ) : ℕ := 14 * (t/16)

theorem packing_step (t : ℕ) : stepSize (packingIndex t) = t/16+1 := by
  unfold packingIndex stepSize
  omega

theorem packing_size {D : Fin 7 → Finset I} {A : Finset X}
    (large : 7*t/16 < score w D A) : stepSize (packingIndex t) ≤ A.card := by
  have h := score_bound (w := w) (D := D) (A := A)
  rw [packing_step]
  omega

theorem packing_depth (h : n * stepSize (packingIndex t) ≤ 2*t) : n ≤ 31 := by
  by_contra! big
  have bound := (Nat.mul_le_mul_right _ big).trans h
  rw [packing_step] at bound
  omega

theorem packing_slots (h : n ≤ 2*t) : slots (packingIndex t) n ≤ 31 :=
  max_le (by decide) (packing_depth ((Nat.div_mul_le_self n _).trans h))

/-- Each additional leaf funds two nodes with 21 pairs each and seven
per-block overhead queries. The remaining charge is linear in cell size. -/
def cellBudget (t n : ℕ) : ℕ := 49 * slots (packingIndex t) n - 21 + 192*n/t

theorem cellBudget_leaf (t n : ℕ) : 21 + (7 + 192*n/t) ≤ cellBudget t n := by
  have : 1 ≤ slots (packingIndex t) n := le_max_left _ _
  unfold cellBudget
  omega

theorem cellBudget_root (pos : 0 < t) (h : n ≤ 2*t) : cellBudget t n ≤ 1882 := by
  have := packing_slots h
  have a : 192*n/t ≤ 384 := by
    rw [Nat.div_le_iff_le_mul_add_pred pos]
    omega
  unfold cellBudget
  omega

theorem cellBudget_split (pos : 0 < t)
    (hu : stepSize (packingIndex t) ≤ u) (hv : stepSize (packingIndex t) ≤ v) :
    21 + cellBudget t u + cellBudget t v ≤ cellBudget t (u+v) := by
  have h := slots_split hu hv
  have one (x) : 1 ≤ slots (packingIndex t) x := le_max_left _ _
  have left := one u
  have right := one v
  have sub : 192*u/t + 192*v/t ≤ 192*(u+v)/t := by
    rw [Nat.le_div_iff_mul_le pos, add_mul, mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  unfold cellBudget
  omega

/-- Each earlier branch has a disjoint sibling of at least one slot.
Even an empty root has room for a first slot. -/
structure PackedPath (w : X → I → Bool) (P : X → Prop) (E : Finset I)
    (W : Set (Finset X)) (t : ℕ) : Prop where
  loc : LocalCell w P E
  room : ∀ A ∈ W, max (stepSize (packingIndex t)) (cell P A).card +
    E.card * stepSize (packingIndex t) ≤ 2*t

theorem PackedPath.depth (path : PackedPath w P E W t) (ne : W.Nonempty) :
    E.card ≤ 30 := by
  obtain ⟨A,ha⟩ := ne
  have := path.room A ha
  have bound : (E.card+1) * stepSize (packingIndex t) ≤ 2*t := by
    rw [Nat.succ_mul]
    omega
  have := packing_depth bound
  omega

theorem PackedPath.mono {U : Set (Finset X)} (path : PackedPath w P E W t) (sub : U ⊆ W) :
    PackedPath w P E U t := ⟨path.loc, fun A h => path.room A (sub h)⟩

theorem PackedPath.branch {i : I} (path : PackedPath w P E W t)
    (big : Split w P i W (packingIndex t)) (b : Bool) :
    PackedPath w (fun x => P x ∧ w x i = b) (insert i E) W t := by
  refine ⟨path.loc.branch i b, fun A ha => ?_⟩
  rw [← side_eq, max_eq_right (big A ha b)]
  have total := path.room A ha
  have cut := side_card w i (cell P A)
  have child := Nat.mul_le_mul_right (stepSize (packingIndex t)) (card_insert_le i E)
  rw [Nat.succ_mul] at child
  have left := big A ha false
  have right := big A ha true
  cases b <;> omega

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
