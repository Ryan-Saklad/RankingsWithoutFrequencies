module

public import RankingsWithoutFrequencies.Foundations.Combinatorics.CubeNeighborhoodSplit

/-! # Closed neighborhoods up to the second Hamming ball -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Combinatorics

open Finset

namespace cubeNeighborhood

variable {I : Type*} [DecidableEq I]

theorem volume_two (n : ℕ) : 2*(1+n+n.choose 2) = n*n+n+2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 = 1+1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem volume_three (n : ℕ) :
    6*(1+n+n.choose 2+n.choose 3) = n*n*n+5*n+6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 = 2+1 from rfl, Nat.choose_succ_succ, Nat.choose_succ_succ,
      Nat.choose_one_right]
    nlinarith [volume_two n]

private theorem small (s : Finset I) (M : Finset (Finset I))
    (lo : 1 ≤ M.card) (hi : M.card ≤ s.card+1) :
    s.card+3+s.card*M.card ≤ 2*(cubeNeighborhood s M).card+M.card := by
  have h := quadratic s M lo
  have hh : M.card*M.card + s.card+1 ≤ (s.card+2)*M.card := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lo
    rw [hk] at hi ⊢
    nlinarith only [Nat.mul_le_mul_left k hi]
  nlinarith only [h, hh]

private theorem upper_branch {n x a m : ℕ} (hn : 1 ≤ n)
    (h : n*n+n+2 ≤ 2*a) (hx : n*n*n+5*n+6 ≤ 6*x)
    (hi : 2*m ≤ (n+1)*(n+1)+(n+1)+2) :
    (n+1)*(n+1)+5*(n+1)+10+2*(n+1)*m ≤ 6*(x+a)+4*m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  nlinarith only [h, hx, Nat.mul_le_mul_left k hi]

private theorem lower_branch {n x y a b : ℕ} (hn : 1 ≤ n) (lo : n+2 ≤ a+b)
    (hx : n+3+n*a ≤ 2*x+a) (hy : n+3+n*b ≤ 2*y+b) :
    (n+1)*(n+1)+5*(n+1)+10+2*(n+1)*(a+b) ≤ 6*(x+y)+4*(a+b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  nlinarith only [hx, hy, Nat.mul_le_mul_left k lo]

private theorem cubic {n c m : ℕ} (hm : n*n+n+2 = 2*m)
    (h : n*n+5*n+10+2*n*m ≤ 6*c+4*m) : n*n*n+5*n+6 ≤ 6*c := by
  nlinarith only [hm, h, congrArg (fun j => n*j) hm]

/-- Linear interpolation of the neighborhood bound between balls of
radii one and two. No condition on coordinates outside `s` is needed. -/
theorem interpolate (s : Finset I) (M : Finset (Finset I)) (lo : s.card+1 ≤ M.card)
    (hi : 2*M.card ≤ s.card*s.card+s.card+2) :
    s.card*s.card+5*s.card+10+2*s.card*M.card ≤
      6*(cubeNeighborhood s M).card + 4*M.card := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    by_cases hd : s.card ≤ 1
    · have := card_le_card (subset s M)
      rcases (show s.card = 0 ∨ s.card = 1 by omega) with h|h <;> rw [h] <;> omega
    obtain ⟨u, A, B, hsub, hu, hc, hab, he⟩ := split (show s.Nonempty from card_pos.mp (by omega)) M
    have hn : 1 ≤ u.card := by omega
    rw [← hc, ← hu] at lo hi ⊢
    by_cases ha : u.card*u.card+u.card+2 ≤ 2*A.card
    · have hS := volume_two u.card
      obtain ⟨V, hV, hVcard⟩ := exists_subset_card_eq
        (show 1+u.card+u.card.choose 2 ≤ A.card by omega)
      have h₁ := ih u hsub V (by omega) (by omega)
      have h₂ := cubic (show u.card*u.card+u.card+2 = 2*V.card by omega) h₁
      have h₃ := upper_branch hn ha h₂ hi
      have H := (Nat.add_le_add (card_le_card (mono u hV)) (le_max_right _ _)).trans he
      omega
    have H := (Nat.add_le_add_left (le_max_left _ _) _).trans he
    by_cases hA : u.card+1 ≤ A.card
    · have h₁ := ih u hsub A hA (by omega)
      by_cases hB : u.card+1 ≤ B.card
      · have h₂ := ih u hsub B hB (by omega)
        nlinarith only [h₁, h₂, H, hi]
      let z := max (cubeNeighborhood u B).card A.card
      have hz : A.card ≤ z := le_max_right _ _
      have h₂ : u.card+3+u.card*B.card ≤ 2*z+B.card := by
        by_cases h0 : 1 ≤ B.card
        · have hy := small u B h0 (by omega)
          have : (cubeNeighborhood u B).card ≤ z := le_max_left _ _
          omega
        rw [show B.card = 0 by omega, Nat.mul_zero]
        omega
      change (cubeNeighborhood u A).card + z ≤ _ at he
      nlinarith only [h₁, h₂, he, hz]
    have h₁ := small u A (by omega) (by omega)
    have h₂ := small u B (by omega) (by omega)
    have h₃ := lower_branch hn lo h₁ h₂
    omega

/-- Any set as large as the ball of radius two has a closed neighborhood
as large as the ball of radius three. -/
theorem ball (s : Finset I) (M : Finset (Finset I))
    (hm : 1+s.card+s.card.choose 2 ≤ M.card) :
    1+s.card+s.card.choose 2+s.card.choose 3 ≤ (cubeNeighborhood s M).card := by
  obtain ⟨V, hV, hVcard⟩ := exists_subset_card_eq hm
  have h := volume_two s.card
  have h₁ := interpolate s V (by omega) (by omega)
  have h₂ := cubic (show s.card*s.card+s.card+2 = 2*V.card by omega) h₁
  have h₃ := volume_three s.card
  have := card_le_card (mono s hV)
  omega

end cubeNeighborhood

/-- Small-family, one-extra-point and radius-two vertex-neighborhood
bounds for arbitrary finite sets of available coordinates. -/
theorem cubeNeighborhoodBounds {I : Type*} [DecidableEq I] : CubeNeighborhoodBounds I :=
  fun s M => ⟨cubeNeighborhood.quadratic s M, cubeNeighborhood.extra s M,
    cubeNeighborhood.ball s M⟩

end RankingsWithoutFrequencies.Foundations.Combinatorics
