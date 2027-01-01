module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinSmallStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinIsolation
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchSides

/-! # How many words can resist a single test? -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {I : Type*}

variable {H F : Finset (I → Bool)} {t k : ℕ} {x y z : I → Bool}

theorem cluster_disjoint {R S : Finset I} {i : I}
    (hr : i ∈ R) (hs : i ∈ S) (diff : x i ≠ y i) :
    Disjoint (cluster H x R) (cluster H y S) := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  exact diff (((mem_filter.mp hv).2 i hr).symm.trans ((mem_filter.mp hv').2 i hs))

/-- Two distinct untestable candidates require at least 2t+2 words. -/
theorem two_untestable (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y)
    (bx : ¬ Testable H x t) (by' : ¬ Testable H y t) : 2*t+2 ≤ H.card := by
  obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
  have big (v) (hv : v ∈ H) (bad : ¬ Testable H v t) : t < (cluster H v {i}).card := by
    have h := many_rivals hv bad {i}
    rw [card_singleton] at h
    omega
  have d : Disjoint (cluster H x {i}) (cluster H y {i}) :=
    cluster_disjoint (mem_singleton_self _) (mem_singleton_self _) diff
  have sub : cluster H x {i} ∪ cluster H y {i} ⊆ H :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have sum := card_le_card sub
  rw [card_union_of_disjoint d] at sum
  have := big _ hx bx
  have := big _ hy by'
  omega

/-- Three untestable words require at least 3t+1 candidates. The first
test isolates one of the three from the other two. A second test then
leaves three disjoint cells of sizes at least t+1, t and t. -/
theorem three_untestable (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (bx : ¬ Testable H x t) (by' : ¬ Testable H y t) (bz : ¬ Testable H z t) :
    3*t+1 ≤ H.card := by
  obtain ⟨i, diff⟩ := Function.ne_iff.mp xy
  have branch (v u : I → Bool) (hv : v ∈ H) (hu : u ∈ H)
      (bv : ¬ Testable H v t) (bu : ¬ Testable H u t)
      (vu : v i ≠ u i) (vz : v i ≠ z i) (uz : u ≠ z) : 3*t+1 ≤ H.card := by
    obtain ⟨j, sep⟩ := Function.ne_iff.mp uz
    let R := ({i, j} : Finset I)
    have d₁ : Disjoint (cluster H v {i}) (cluster H u R) :=
      cluster_disjoint (mem_singleton_self _) (mem_insert_self _ _) vu
    have d₂ : Disjoint (cluster H v {i}) (cluster H z R) :=
      cluster_disjoint (mem_singleton_self _) (mem_insert_self _ _) vz
    have d₃ : Disjoint (cluster H u R) (cluster H z R) :=
      cluster_disjoint (by simp [R]) (by simp [R]) sep
    have sub : cluster H v {i} ∪ (cluster H u R ∪ cluster H z R) ⊆ H :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    have count := card_le_card sub
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨d₁, d₂⟩),
      card_union_of_disjoint d₃] at count
    have h₁ := many_rivals hv bv {i}
    have h₂ := many_rivals hu bu R
    have h₃ := many_rivals hz bz R
    have le : R.card ≤ 2 := card_le_two
    rw [card_singleton] at h₁
    omega
  rcases both_sides diff (z i) with a | a
  · exact branch y x hy hx by' bx diff.symm (by rw [← a]; exact diff.symm) xz
  · exact branch x y hx hy bx by' diff (by rw [← a]; exact diff) yz

/-- A family with fewer than 3t+1 words has at most two members
that cannot be checked with t coordinates. -/
theorem few_untestable (size : H.card < 3*t+1) (sub : F ⊆ H)
    (bad : ∀ x ∈ F, ¬ Testable H x t) : F.card ≤ 2 := by
  by_contra! many
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < F.card by omega)
  obtain ⟨z, hz, fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x, y} : Finset (I → Bool)).card < F.card from card_le_two.trans_lt many)
  have xz : x ≠ z := by intro h; subst z; exact fresh (mem_insert_self _ _)
  have yz : y ≠ z := by intro h; subst z; exact fresh (mem_insert_of_mem (mem_singleton_self _))
  exact (not_lt_of_ge (three_untestable (sub hx) (sub hy) (sub hz)
    ne xz yz (bad x hx) (bad y hy) (bad z hz))) size

/-- With one coordinate reserved for a new bit, there are at most
two unresolved old words, at most one below the balanced threshold,
and none at width one. -/
theorem old_hard (width : Admissible t k) (size : H.card ≤ k) (sub : F ⊆ H)
    (bad : ∀ x ∈ F, ¬ Testable H x (t-1)) :
    F.card ≤ 2 ∧ (k < 2*t → F.card ≤ 1) ∧ (t = 1 → F.card = 0) := by
  obtain ⟨pos, cap, extra⟩ := width
  have few (small : k < 2*t) : F.card ≤ 1 := by
    by_contra! many
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp many
    have := two_untestable (sub hx) (sub hy) ne (bad x hx) (bad y hy)
    omega
  refine ⟨?_, few, ?_⟩
  · rcases extra with small | high
    · exact (few small).trans (by decide)
    · exact few_untestable (by omega) sub bad
  · intro one
    by_contra! ne
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    have many := many_rivals (sub hx) (bad x hx) ∅
    simp [cluster] at many
    omega

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
