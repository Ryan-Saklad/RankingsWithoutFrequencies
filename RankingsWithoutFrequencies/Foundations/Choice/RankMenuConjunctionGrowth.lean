module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuConjunctionPath
import Mathlib.Tactic

@[expose] public section

/-! # Extending a single marked prefix to a supported ranking -/

namespace RankingsWithoutFrequencies.Foundations.Choice.RankPrefix

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (ok : V → Finset V → Prop)
variable {upper : Bool} {f g : V → Finset V → ℕ} {K J : ℕ}

/-- At a node reached without a failure, take a marked edge. After failure,
use one of the places that are not reserved for marked prefixes. -/
def usesCapacity (f g : V → Finset V → ℕ) (r : Equiv.Perm V) (A : Finset V) : Prop :=
  ∀ i ∈ A, let B := rankLowerSet r i
           if clean ok r (B.erase i) then 0 < g i B else g i B < f i B

private theorem arrival_le (feas : Feasible ok upper f g J) (A : Finset V) (i : V) :
    (if ok i A then g i A else 0) ≤ f i A := by
  split
  · exact feas.bound i A
  · exact Nat.zero_le _

private theorem keep_clean {q r : Equiv.Perm V} {S : Finset V}
    (keep : ∀ i ∈ S, rankLowerSet q i = rankLowerSet r i) {T : Finset V} (sub : T ⊆ S) :
    clean ok q T ↔ clean ok r T := by
  unfold clean
  exact forall_congr' fun i => forall_congr' fun hi => by rw [keep i (sub hi)]

/-- A positive supply of marks gives a full ranking that both satisfies the
desired query and consumes only the designated capacity on every edge. -/
theorem grow [Nonempty V] (flow : IntegralRankFlow f K) (feas : Feasible ok upper f g J)
    (positive : 0 < J) :
    ∃ r : Equiv.Perm V, r ∈ target ok upper ∧ usesCapacity ok f g r univ := by
  let active (r : Equiv.Perm V) (S : Finset V) :=
    (clean ok r S → 0 < (∑ i, if ok i S then g i S else 0) + (if S = ∅ then J else 0)) ∧
    (¬clean ok r S → (∑ i, if ok i S then g i S else 0) < ∑ i, f i S)
  have step (S : Finset V) : ∀ r : Equiv.Perm V,
      StrictTop (fun x => OrderDual.toDual (r x)) S →
      usesCapacity ok f g r S → active r S → (upper = true → clean ok r S) →
      ∃ q : Equiv.Perm V, q ∈ target ok upper ∧ usesCapacity ok f g q univ := by
    refine strongDownwardInductionOn S (n := Fintype.card V) ?_ (card_le_univ _)
    intro A ih _ r bottom used live pass
    by_cases top : A = univ
    · subst A
      refine ⟨r, ⟨?_, pass⟩, used⟩
      intro h
      by_contra wrong
      have positiveIn := live.1 h
      rw [feas.balance univ (fun _ => Bool.eq_false_iff.mpr wrong)] at positiveIn
      simp [rankFlowOutgoing] at positiveIn
    have bg := feas.balance A (fun eq => (top eq).elim)
    have bf := flow.balance A
    rw [ite_eq_right top, add_zero] at bf
    have nextEdge : ∃ i ∉ A, if clean ok r A then 0 < g i (insert i A)
        else g i (insert i A) < f i (insert i A) := by
      by_cases cleanA : clean ok r A
      · have out := live.1 cleanA
        rw [bg] at out
        obtain ⟨i, hi, hm⟩ := exists_ne_zero_of_sum_ne_zero out.ne'
        exact ⟨i, (mem_filter.mp hi).2, by simpa [cleanA] using Nat.pos_of_ne_zero hm⟩
      have nonempty : A ≠ ∅ := fun h => cleanA (h.symm ▸ clean_empty ok r)
      have out : rankFlowOutgoing g A < rankFlowOutgoing f A := by
        rw [← bg, ← bf, ite_eq_right nonempty, ite_eq_right nonempty, add_zero, add_zero]
        exact live.2 cleanA
      by_contra! no
      apply out.not_ge
      exact sum_le_sum fun i hi => by simpa [cleanA] using no i (mem_filter.mp hi).2
    obtain ⟨i, hi, cost⟩ := nextEdge
    obtain ⟨q, hq, atEdge, keep⟩ := extend_rank_bottom r A hi bottom
    have same := keep_clean ok keep (Subset.rfl : A ⊆ A)
    have nextClean : clean ok q (insert i A) ↔ clean ok r A ∧ ok i (insert i A) := by
      constructor
      · intro h
        exact ⟨same.mp (fun j hj => h j (mem_insert_of_mem hj)), atEdge ▸ h i (mem_insert_self _ _)⟩
      · rintro ⟨h, edge⟩ j hj
        rcases mem_insert.mp hj with rfl | old
        · rwa [atEdge]
        · exact same.mpr h j old
    refine ih (card_le_univ _) (ssubset_insert hi) q hq ?_ ?_ ?_
    · intro j hj
      dsimp only
      rcases mem_insert.mp hj with rfl | old
      · rwa [atEdge, erase_insert hi, same]
      · have sub : (rankLowerSet r j).erase j ⊆ A := by
          intro a ha
          by_contra out
          have ha' : r a ≤ r j := (mem_rankLowerSet r j a).mp (mem_of_mem_erase ha)
          exact (not_le_of_gt (show r j < r a from bottom j old a out)) ha'
        rw [keep j old, keep_clean ok keep sub]
        exact used j old
    · constructor
      · intro h
        obtain ⟨prev, permit⟩ := nextClean.mp h
        have hpos : 0 < g i (insert i A) := by simpa [prev] using cost
        have one := single_le_sum
          (f := fun j => if ok j (insert i A) then g j (insert i A) else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [ite_eq_left permit] at one
        exact lt_of_lt_of_le hpos (le_trans one (Nat.le_add_right _ _))
      · intro bad
        apply sum_lt_sum (fun j _ => arrival_le ok feas _ j)
        refine ⟨i, mem_univ _, ?_⟩
        by_cases prev : clean ok r A
        · have no : ¬ok i (insert i A) := fun h => bad (nextClean.mpr ⟨prev, h⟩)
          rw [ite_eq_right no]
          exact lt_of_lt_of_le (by simpa [prev] using cost) (feas.bound i _)
        have slack : g i (insert i A) < f i (insert i A) := by simpa [prev] using cost
        split <;> omega
    · intro hu
      have prev := pass hu
      refine nextClean.mpr ⟨prev, ?_⟩
      by_contra bad
      have hz := feas.valid i _ hu bad
      simp [prev, hz] at cost
  exact step ∅ (Equiv.refl _) (by simp [StrictTop]) (by simp [usesCapacity])
    ⟨fun _ => Nat.add_pos_right _ (by simp [positive]), fun bad => (bad (clean_empty ok _)).elim⟩
    (fun _ => clean_empty ok _)

end RankingsWithoutFrequencies.Foundations.Choice.RankPrefix
