module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinPairs

/-! # Charging recursive splits to disjoint populations -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {t n u v : ℕ} {w : X → I → Bool}
    {P : X → Prop} {L E : Finset I} {W : Set (Finset X)}

/-- Minimum number of members on each side of a split. -/
def stepSize (t : ℕ) : ℕ := t/14+1

/-- Upper bound on the number of final cells below a given cell. -/
def slots (t n : ℕ) : ℕ := max 1 (n / stepSize t)

/-- Budget for the remaining tree. Two child budgets leave at least
fifty queries free for the parent. -/
def price (t n : ℕ) : ℕ := 500 * slots t n - 50

theorem step_bound {D : Fin 7 → Finset I} {A : Finset X} (large : t/2 < score w D A) :
    stepSize t ≤ A.card := by
  have h := score_bound (w := w) (D := D) (A := A)
  unfold stepSize
  omega

theorem depth_bound (h : n * stepSize t ≤ 2*t) : n ≤ 28 := by
  by_contra! big
  have := (Nat.mul_le_mul_right (stepSize t) big).trans h
  unfold stepSize at this
  omega

theorem slots_bound (h : n ≤ 2*t) : slots t n ≤ 28 :=
  max_le (by decide) (depth_bound ((Nat.div_mul_le_self n _).trans h))

theorem slots_split (hu : stepSize t ≤ u) (hv : stepSize t ≤ v) :
    slots t u + slots t v ≤ slots t (u+v) := by
  have pos : 0 < stepSize t := Nat.succ_pos _
  have le (z : ℕ) (hz : stepSize t ≤ z) : 1 ≤ z / stepSize t :=
    (Nat.le_div_iff_mul_le pos).mpr (by simpa)
  unfold slots
  rw [max_eq_right (le u hu), max_eq_right (le v hv)]
  apply le_trans _ (le_max_right _ _)
  rw [Nat.le_div_iff_mul_le pos, add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self u _) (Nat.div_mul_le_self v _)

theorem price_min (t n : ℕ) : 450 ≤ price t n := by
  unfold price slots
  omega

theorem price_max (h : n ≤ 2*t) : price t n ≤ 13950 := by
  have := slots_bound h
  unfold price
  omega

theorem price_split (hu : stepSize t ≤ u) (hv : stepSize t ≤ v) :
    50 + price t u + price t v ≤ price t (u+v) := by
  have h := slots_split hu hv
  have one (x) : 1 ≤ slots t x := le_max_left _ _
  have := one u
  have := one v
  unfold price
  omega

/-- Every ancestor split removed at least one full step in the sibling
branch. The room bound also limits the number of path coordinates. -/
structure Path (w : X → I → Bool) (P : X → Prop) (E : Finset I)
    (W : Set (Finset X)) (t : ℕ) : Prop where
  loc : LocalCell w P E
  room : ∀ A ∈ W, (cell P A).card + E.card * stepSize t ≤ 2*t

/-- Both children are large in every compatible population. -/
def Split (w : X → I → Bool) (P : X → Prop) (i : I) (W : Set (Finset X)) (t : ℕ) : Prop :=
  ∀ A ∈ W, ∀ b, stepSize t ≤ (side w i b (cell P A)).card

theorem Path.depth (path : Path w P E W t) (ne : W.Nonempty) : E.card ≤ 28 := by
  obtain ⟨A, ha⟩ := ne
  have := path.room A ha
  exact depth_bound (by omega : E.card * stepSize t ≤ 2*t)

theorem Path.mono {U : Set (Finset X)} (path : Path w P E W t) (sub : U ⊆ W) :
    Path w P E U t := ⟨path.loc, fun A h => path.room A (sub h)⟩

theorem Path.branch {i : I} (path : Path w P E W t) (big : Split w P i W t) (b : Bool) :
    Path w (fun x => P x ∧ w x i = b) (insert i E) W t := by
  refine ⟨path.loc.branch i b, fun A ha => ?_⟩
  rw [← side_eq]
  have total := path.room A ha
  have cut := side_card w i (cell P A)
  have child := Nat.mul_le_mul_right (stepSize t) (card_insert_le i E)
  rw [Nat.succ_mul] at child
  have left := big A ha false
  have right := big A ha true
  cases b <;> omega

/-- The certified words and optional lists from two children combine by
union, including when a word is represented in both children. -/
theorem combine {i : I} {A : Finset X} {p q : Lists L}
    (left : stepSize t ≤ (side w i false A).card)
    (right : stepSize t ≤ (side w i true A).card)
    (hp : Covers (profiles w L (side w i false A)) (slots t (side w i false A).card) p)
    (hq : Covers (profiles w L (side w i true A)) (slots t (side w i true A).card) q) :
    Covers (profiles w L A) (slots t A.card) (p.1 ∪ q.1, p.2 ∪ q.2) := by
  have he : profiles w L A =
      profiles w L (side w i false A) ∪ profiles w L (side w i true A) := by
    unfold profiles
    rw [← image_union, side_union]
  rw [he]
  refine ⟨union_subset_union hp.1 hq.1, ?_, ?_⟩
  · refine (union_subset_union hp.2.1 hq.2.1).trans ?_
    intro y hy
    simp only [mem_union] at hy ⊢
    tauto
  · have split := slots_split left right
    rw [side_card] at split
    exact (card_union_le _ _).trans ((Nat.add_le_add hp.2.2 hq.2.2).trans split)

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
