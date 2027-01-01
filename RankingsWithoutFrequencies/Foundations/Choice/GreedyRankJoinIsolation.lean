module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchPack

/-! # Isolating optional words in a finite candidate family -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {I : Type*}

variable {H F : Finset (I → Bool)} {t k : ℕ} {x : I → Bool}

/-- The candidate cell matching x on R. -/
noncomputable def cluster (H : Finset (I → Bool)) (x : I → Bool) (R : Finset I) :=
  H.filter fun y => ∀ i ∈ R, y i = x i

/-- A word can be checked in one query if some t or fewer coordinates
distinguish it from every rival in the candidate family. -/
def Testable (H : Finset (I → Bool)) (x : I → Bool) (t : ℕ) : Prop :=
  ∃ R : Finset I, R.card ≤ t ∧ ∀ y ∈ H, (∀ i ∈ R, y i = x i) → y = x

/-- A word that cannot be checked retains many rivals even after
accounting for any already selected coordinates. -/
theorem many_rivals (hx : x ∈ H) (bad : ¬ Testable H x t) (R : Finset I) :
    t+1 < R.card + (cluster H x R).card := by
  by_contra! small
  obtain ⟨S, cost, sep⟩ := separate (cluster H x R)
  have hit : x ∈ cluster H x R := mem_filter.mpr ⟨hx, fun _ _ => rfl⟩
  have pos := card_pos.mpr (show (cluster H x R).Nonempty from ⟨x, hit⟩)
  refine bad ⟨R ∪ S, (card_union_le _ _).trans (by omega), ?_⟩
  intro y hy eq
  exact sep y (mem_filter.mpr ⟨hy, fun i hi => eq i (mem_union_left _ hi)⟩)
    x hit (fun i hi => eq i (mem_union_right _ hi))

variable [DecidableEq (I → Bool)]

/-- If no optional word can be checked, their disjoint cells force
a lower bound on the size of the rest of the candidate family. Here
H and F need not be disjoint. -/
theorem untestable_bound (bad : ∀ x ∈ F, ¬ Testable (H ∪ F) x t) :
    F.card * (t+2-F.card) ≤ H.card := by
  by_cases huge : t+2 ≤ F.card
  · simp [Nat.sub_eq_zero_of_le huge]
  obtain ⟨R, size, sep⟩ := separate F
  let C (x) := cluster (H ∪ F) x R
  have large (x) (hx : x ∈ F) : t+2-F.card+1 ≤ (C x).card := by
    have h := many_rivals (mem_union_right H hx) (bad x hx) R
    have pos := card_pos.mpr (show F.Nonempty from ⟨x, hx⟩)
    unfold C
    omega
  have dis : (F : Set (I → Bool)).PairwiseDisjoint C := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun z hz hz' => ne (sep x hx y hy fun i hi => ?_)
    exact ((mem_filter.mp hz).2 i hi).symm.trans ((mem_filter.mp hz').2 i hi)
  have sub : F.biUnion C ⊆ H ∪ F := by
    intro y hy
    obtain ⟨x, _, hit⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hit).1
  have sum := sum_le_sum (s := F) large
  rw [sum_const, smul_eq_mul, Nat.mul_succ, ← card_biUnion dis] at sum
  exact Nat.le_of_add_le_add_right (sum.trans ((card_le_card sub).trans (card_union_le H F)))

/-- While too many optional words remain, one of them can be tested.
For r optional candidates between two and t, the obstruction would
require r(t+2−r) ≥ 2t confirmed words. For r = 1 it requires t+1. -/
theorem find_testable (confirmed : H.card < k) (cap : k ≤ 2*t)
    (few : F.card ≤ t) (progress : tolerance t k < F.card) :
    ∃ x ∈ F, Testable (H ∪ F) x t := by
  by_contra! bad
  have bound := untestable_bound bad
  by_cases one : F.card ≤ 1
  · unfold tolerance at progress
    split at progress
    case isFalse => omega
    rw [show F.card = 1 from by omega, one_mul] at bound
    omega
  have h : 2*t ≤ F.card * (t+2-F.card) := by
    have e : F.card*(t+2-F.card) + F.card*F.card = F.card*(t+2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have grow := Nat.mul_le_mul_right (t-F.card) (show 2 ≤ F.card by omega)
    have f : F.card*(t-F.card) + F.card*F.card = F.card*t := by
      rw [← Nat.mul_add, Nat.sub_add_cancel few]
    rw [Nat.mul_sub] at grow
    rw [Nat.mul_add] at e
    omega
  omega

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
