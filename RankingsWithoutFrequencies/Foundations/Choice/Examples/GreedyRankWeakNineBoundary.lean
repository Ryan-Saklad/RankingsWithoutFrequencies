module

public import RankingsWithoutFrequencies.Foundations.Combinatorics.CubeNeighborhoodSplit

/-! # The neighborhood of nine points in five dimensions -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open Finset RankingsWithoutFrequencies.Foundations.Combinatorics

/-- Lower bounds for at most nine points, listed by dimension.
Each entry bounds every possible split into two smaller cubes. -/
private def table (d m : ℕ) : ℕ :=
  match d with
  | 0 => m
  | 1 => [0,2,2,4,4,6,6,8,8,10][m]?.getD 0
  | 2 => [0,3,4,4,4,7,8,8,8,11][m]?.getD 0
  | 3 => [0,4,6,7,7,8,8,8,8,12][m]?.getD 0
  | 4 => [0,5,8,10,11,11,13,14,14,15][m]?.getD 0
  | _ => [0,6,10,13,15,16,16,19,21,22][m]?.getD 0

set_option maxHeartbeats 800000 in
private theorem table_step : ∀ d : Fin 5, ∀ a b : Fin 10,
    b.val ≤ a.val → a.val+b.val ≤ 9 →
      table (d.val+1) (a.val+b.val) ≤ table d.val a.val + max (table d.val b.val) a.val := by
  decide +kernel

private theorem table_bound {I : Type*} [DecidableEq I] (s : Finset I)
    (M : Finset (Finset I)) (hd : s.card ≤ 5) (hm : M.card ≤ 9) :
    table s.card M.card ≤ (cubeNeighborhood s M).card := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · exact card_le_card (cubeNeighborhood.subset _ M)
    obtain ⟨u, A, B, hsub, hu, hc, hab, he⟩ := cubeNeighborhood.split h M
    have ihA := ih u hsub A (by omega) (by omega)
    have ihB := ih u hsub B (by omega) (by omega)
    rw [← hc, ← hu]
    exact (table_step ⟨u.card, by omega⟩ ⟨A.card, by omega⟩ ⟨B.card, by omega⟩
      hab (show A.card+B.card ≤ 9 by omega)).trans
        ((Nat.add_le_add ihA (max_le_max ihB (le_refl _))).trans he)

/-- Nine cube vertices have a closed neighborhood of at least 22 points
when five distinct bit positions may be flipped. -/
theorem cubeNeighborhood_nine {I : Type*} [DecidableEq I] {s : Finset I}
    {M : Finset (Finset I)} (hd : s.card = 5) (hm : M.card = 9) :
    22 ≤ (cubeNeighborhood s M).card := by
  have h := table_bound s M hd.le hm.le
  rw [hd,hm] at h
  exact h

end RankingsWithoutFrequencies.Foundations.Choice.Examples
