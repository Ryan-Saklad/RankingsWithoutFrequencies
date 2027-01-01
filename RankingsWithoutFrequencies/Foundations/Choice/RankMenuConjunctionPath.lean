module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankFlow
import Mathlib.Tactic

@[expose] public section

/-! # Paths that stop at the first forbidden edge

We read a ranking from worst to best, adding one alternative at a time.
A marked prefix carries one unit up through the first forbidden edge.
If none occurs, the mark reaches the full set. In the upper problem only
permitted edges may carry marks. In the lower problem all marked paths
must encounter a forbidden edge. -/

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPrefix

open RankingsWithoutFrequencies.Foundations.Probability Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- An edge may be used unless it witnesses a failure of a specified winner. -/
def permitted (req : Set (RankMenu V × V)) (j : V) (A : Finset V) : Prop :=
  ∀ S i, (S, i) ∈ req → j ∈ S.1 → S.1 ⊆ A → j = i

variable (ok : V → Finset V → Prop)

/-- All additions of members of a set use permitted edges of the ranking. -/
def clean (r : Equiv.Perm V) (A : Finset V) : Prop :=
  ∀ i ∈ A, ok i (rankLowerSet r i)

/-- Positive queries require all edges to pass. Negative queries require at least
one failure. Maximizing the latter gives a lower bound on the former. -/
def target (upper : Bool) : Set (Equiv.Perm V) :=
  {r | clean ok r univ ↔ upper = true}

theorem permitted_iff (r : Equiv.Perm V) (req : Set (RankMenu V × V)) :
    clean (permitted req) r univ ↔ r ∈ simultaneousRankWinners req := by
  constructor
  · intro h S i reqS
    have hw := (rankMenuChoice_eq_iff_subset_rankLowerSet r S (rankMenuChoice r S)).mp rfl
    exact h (rankMenuChoice r S) (mem_univ _) S i reqS hw.1 hw.2
  · intro h j _ S i reqS hj lower
    exact ((rankMenuChoice_eq_iff_subset_rankLowerSet r S j).mpr ⟨hj, lower⟩).symm.trans
      (h S i reqS)

@[simp] theorem clean_empty (r : Equiv.Perm V) : clean ok r ∅ := by simp [clean]

/-- Indicator on the traversed edges up to and including the first failure. -/
noncomputable def mark (r : Equiv.Perm V) (i : V) (A : Finset V) : ℕ :=
  if clean ok r (A.erase i) then rankPathEdge r i A else 0

theorem mark_le (r : Equiv.Perm V) (i : V) (A : Finset V) :
    mark ok r i A ≤ rankPathEdge r i A := by
  unfold mark
  split <;> simp

theorem mark_eq (r : Equiv.Perm V) (i : V) (A : Finset V) :
    (if ok i A then mark ok r i A else 0) =
      if clean ok r A then rankPathEdge r i A else 0 := by
  by_cases h : rankLowerSet r i = A
  · have hi : i ∈ A := h ▸ (mem_rankLowerSet r i i).mpr le_rfl
    have iff : clean ok r A ↔ ok i A ∧ clean ok r (A.erase i) := by
      constructor
      · exact fun a => ⟨h ▸ a i hi, fun j hj => a j (mem_of_mem_erase hj)⟩
      · rintro ⟨pass, rest⟩ j hj
        by_cases eq : j = i
        · subst j
          exact h.symm ▸ pass
        exact rest j (mem_erase.mpr ⟨eq, hj⟩)
    simp only [mark, iff]
    split_ifs <;> tauto
  simp [mark, rankPathEdge, h]

theorem mark_in (r : Equiv.Perm V) (A : Finset V) :
    (∑ i, if ok i A then mark ok r i A else 0) =
      if clean ok r A then ∑ i, rankPathEdge r i A else 0 := by
  simp only [mark_eq]
  by_cases h : clean ok r A <;> simp [h]

theorem mark_out (r : Equiv.Perm V) (A : Finset V) :
    rankFlowOutgoing (mark ok r) A =
      if clean ok r A then rankFlowOutgoing (rankPathEdge r) A else 0 := by
  have edge (i : V) (hi : i ∈ univ.filter (· ∉ A)) :
      mark ok r i (insert i A) =
        if clean ok r A then rankPathEdge r i (insert i A) else 0 := by
    simp [mark, erase_insert (mem_filter.mp hi).2]
  unfold rankFlowOutgoing
  rw [sum_congr rfl edge]
  by_cases h : clean ok r A <;> simp [h]

theorem mark_balance (r : Equiv.Perm V) (upper : Bool) (hit : r ∈ target ok upper)
    (A : Finset V) (stop : A = univ → upper = false) :
    (∑ i, if ok i A then mark ok r i A else 0) + (if A = ∅ then 1 else 0) =
      rankFlowOutgoing (mark ok r) A := by
  rw [mark_in, mark_out]
  by_cases h : clean ok r A
  · have hn : A ≠ univ := by
      intro top
      have okTop := (show clean ok r univ ↔ upper = true from hit).mp (top ▸ h)
      simp [okTop] at stop
      exact stop top
    simpa only [ite_eq_left h, ite_eq_right hn, add_zero] using (rankPathEdge_integralFlow r).balance A
  · have hn : A ≠ ∅ := by
      rintro rfl
      exact h (clean_empty ok r)
    simp [h, hn]

theorem mark_valid (r : Equiv.Perm V) (hit : r ∈ target ok true)
    (i : V) (A : Finset V) (bad : ¬ok i A) : mark ok r i A = 0 := by
  have all := (show clean ok r univ ↔ true = true from hit).mpr rfl
  have ne : rankLowerSet r i ≠ A := fun h => bad (h ▸ all i (mem_univ _))
  simp [mark, rankPathEdge, ne]

/-- Feasible integral marks can end only at forbidden arcs in the lower
problem and only at the full set in the upper problem. -/
structure Feasible (upper : Bool) (f g : V → Finset V → ℕ) (J : ℕ) : Prop where
  bound : ∀ i A, g i A ≤ f i A
  valid : ∀ i A, upper = true → ¬ok i A → g i A = 0
  balance : ∀ A, (A = univ → upper = false) →
    (∑ i, if ok i A then g i A else 0) + (if A = ∅ then J else 0) =
      rankFlowOutgoing g A

end RankingsWithoutFrequencies.Foundations.Choice.RankPrefix
