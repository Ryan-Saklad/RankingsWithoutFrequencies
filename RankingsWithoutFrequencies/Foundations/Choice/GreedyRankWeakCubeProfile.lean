module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCubeProfileStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCubePairs
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakHidden
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakPartial
public import RankingsWithoutFrequencies.Foundations.Combinatorics.CubeNeighborhoodBall
import Mathlib.Tactic.IntervalCases

/-! # Exact small cube overlaps and the cubic obstruction -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankingsWithoutFrequencies.Foundations.Combinatorics
open scoped symmDiff

variable {I : Type*} [DecidableEq I] [Fintype I] {t m c : ℕ}

/-- The closed neighborhood is the disjoint union of the private set and
the least common set for that particular choice of private words. -/
theorem card_cubeNeighborhood_univ (M : Finset (Finset I)) :
    (cubeNeighborhood univ M).card = M.card + (weakCubeBoundary M).card := by
  have e : cubeNeighborhood univ M = M ∪ weakCubeBoundary M := by
    ext x
    simp only [cubeNeighborhood.mem, mem_univ, true_and, mem_union, mem_weakCubeBoundary]
    by_cases h : x ∈ M <;> simp [h]
  rw [e, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h h' => (mem_weakCubeBoundary.mp h').2 h

/-- Every attainable common count covers the external boundary of some
set of exactly the specified number of private vertices. -/
theorem weakCubeOverlaps.bound (n : Fintype.card I = t+1) (hc : c ∈ weakCubeOverlaps I t m) :
    ∃ M : Finset (Finset I), M.card = m ∧ (cubeNeighborhood univ M).card ≤ m+c := by
  obtain ⟨A,B,h,diff,rfl⟩ := hc
  have sub := (weakPatternCube t n (A ∆ B)).2
    (show A ∩ B ∈ _ from ⟨A,B,h,rfl,rfl⟩)
  refine ⟨A ∆ B, diff, ?_⟩
  rw [card_cubeNeighborhood_univ, diff]
  exact Nat.add_le_add_left (card_le_card sub) _

private theorem initial_upper (n : Fintype.card I = t+1) (hm : m ≤ t+2) :
    ∃ c ∈ weakCubeOverlaps I t m, 2*c+m*(m+1) = 2*(m*(t+1)+1) := by
  by_cases h : m ≤ t+1
  · obtain ⟨Z,U,sz,dis,count,same⟩ := weakHiddenUnits t m n h
    obtain ⟨A,B,he,left,right,meet⟩ := same.hidden_partition dis
      (show m+0 ≤ U.card by omega)
    exact ⟨Z.card, ⟨A,B,he,by rw [SameWeakPatterns.private_card,left,right,add_zero],
      by rw [meet]⟩,count⟩
  obtain ⟨Z,U,sz,dis,hz,hu,count,same⟩ := weakHiddenEndpoint t n
  have inter : (Z ∪ U) ∩ insert ∅ Z = Z := by
    ext x
    by_cases h : x = ∅
    · simp [h,hz,hu]
    simp [h]
    exact Or.inl
  refine ⟨Z.card, ⟨_,_,same,?_,by rw [inter]⟩,?_⟩
  · have h₁ := card_sdiff_add_card_inter (Z ∪ U) (insert ∅ Z)
    have h₂ := card_sdiff_add_card_inter (insert ∅ Z) (Z ∪ U)
    rw [inter, card_union_of_disjoint dis] at h₁
    rw [inter_comm, inter, card_insert_of_notMem hz] at h₂
    rw [SameWeakPatterns.private_card]
    omega
  · rw [show m = t+2 by omega, count]
    nlinarith only [cubeNeighborhood.volume_two (t+1)]

/-- In dimension `t+1`, the quadratic minimum holds for all nonzero
private counts through `t+2`. -/
theorem weakCubeOverlaps.initial (n : Fintype.card I = t+1) (lo : 1 ≤ m) (hi : m ≤ t+2) :
    ∃ c : ℕ, IsLeast (weakCubeOverlaps I t m) c ∧ 2*c+m*(m+1) = 2*(m*(t+1)+1) := by
  obtain ⟨c,hc,eq⟩ := initial_upper n hi
  refine ⟨c, ⟨hc, ?_⟩, eq⟩
  intro b hb
  obtain ⟨M,hm,H⟩ := weakCubeOverlaps.bound n hb
  have h := cubeNeighborhood.quadratic univ M (by omega)
  rw [card_univ, n, hm] at h
  nlinarith only [h,H,eq]

/-- The lower bound for `t+3` private vertices is realized by the
radius-one ball together with one pair. -/
theorem weakCubeOverlaps.extra (n : Fintype.card I = t+1) (ht : 2 ≤ t) :
    IsLeast (weakCubeOverlaps I t (t+3)) ((t+1).choose 2 + t-2) := by
  have lower : ∀ c ∈ weakCubeOverlaps I t (t+3), (t+1).choose 2 + t-2 ≤ c := by
    intro c hc
    obtain ⟨M, hm, H⟩ := weakCubeOverlaps.bound n hc
    have h := cubeNeighborhood.extra univ M (by rw [card_univ,n,hm])
    rw [card_univ,n] at h
    have := cubeNeighborhood.volume_two (t+1)
    omega
  refine ⟨?_, lower⟩
  let J := (univ : Finset I)
  have hj : J.card = t+1 := card_univ.trans n
  obtain ⟨P,sub,hp⟩ := exists_subset_card_eq (show 2 ≤ J.card by omega)
  let M := insert P (insert ∅ (J.powersetCard 1))
  have count : M.card = t+3 := by
    have non : P ≠ ∅ := ne_empty_iff_nonempty.mpr (card_pos.mp (by omega))
    have no : P ∉ insert ∅ (J.powersetCard 1) := by simp [non,hp]
    unfold M
    rw [card_insert_of_notMem no,card_insert_of_notMem (by simp),card_powersetCard,hj,
      Nat.choose_one_right]
  obtain ⟨A,B,same,diff,meet⟩ := (weakPatternCube t n M).1
  have hM : (weakCubeBoundary M).card ∈ weakCubeOverlaps I t (t+3) :=
    ⟨A,B,same,by rw [diff,count],by rw [meet]⟩
  suffices h : (weakCubeBoundary M).card ≤ (t+1).choose 2 + t-2 from
    (le_antisymm h (lower _ hM)) ▸ hM
  have pp : P ∈ J.powersetCard 2 := mem_powersetCard.mpr ⟨sub,hp⟩
  have pos := card_pos.mpr (show (J.powersetCard 2).Nonempty from ⟨P,pp⟩)
  rw [card_powersetCard,hj] at pos
  rw [show weakCubeBoundary M = _ from weakCubeBoundary_pair P hp]
  refine (card_union_le _ _).trans ((Nat.add_le_add (le_refl _) card_image_le).trans ?_)
  rw [card_erase_of_mem pp,card_powersetCard,card_sdiff_of_subset sub,card_univ,n,hp]
  omega

/-- The external boundary when there are `t²` private words is at least
`(t+1)(t²−4t+12)/6` in the dimension-`t+1` cube. -/
theorem weakCubeOverlaps.cubic (n : Fintype.card I = t+1) (ht : 4 ≤ t)
    (hc : c ∈ weakCubeOverlaps I t (t*t)) : (t+1)*(t*t+12) ≤ 6*c+4*t*(t+1) := by
  obtain ⟨M,hm,H⟩ := weakCubeOverlaps.bound n hc
  have h := cubeNeighborhood.ball univ M (by
    rw [card_univ,n,hm]
    nlinarith [cubeNeighborhood.volume_two (t+1)])
  rw [card_univ,n] at h
  nlinarith only [h,H,cubeNeighborhood.volume_three (t+1)]

/-- The cube has enough distinct words to realize the comparison
for every positive width. -/
theorem weakCubeOverlaps.square_nonempty (n : Fintype.card I = t+1) :
    (weakCubeOverlaps I t (t*t)).Nonempty := by
  have large (k : ℕ) : k*k ≤ 2^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : 3 ≤ k
      · rw [pow_succ]
        nlinarith
      interval_cases k <;> decide
  have h : t*t ≤ (univ : Finset (Finset I)).card := by
    rw [card_univ, Fintype.card_finset, n]
    exact large t
  obtain ⟨M,_,hm⟩ := exists_subset_card_eq h
  obtain ⟨A,B,he,hd,_⟩ := (weakPatternCube t n M).1
  exact ⟨_,A,B,he,by rw [hd,hm],rfl⟩

/-- Exact initial overlap profile and the large cube lower bound. -/
theorem weakCubeProfile : WeakCubeProfile I := by
  intro t n
  exact ⟨fun _ => weakCubeOverlaps.initial n, weakCubeOverlaps.extra n,
    fun ht => ⟨weakCubeOverlaps.square_nonempty n, fun _ => weakCubeOverlaps.cubic n ht⟩⟩

end RankingsWithoutFrequencies.Foundations.Choice
