module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement

/-! # Finite packing and separation for weak binary tests -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakBatch

variable {X I : Type*}

/-- Divide a finite set of tests into a specified number of bounded blocks. -/
theorem blocks {m a : ℕ} (E : Finset I) (size : E.card ≤ m*a) :
    ∃ D : Fin m → Finset I, (∀ j, D j ⊆ E ∧ (D j).card ≤ a) ∧
      ∀ i ∈ E, ∃ j, i ∈ D j := by
  induction m generalizing E with
  | zero =>
      have emp : E = ∅ := card_eq_zero.mp (by simpa using size)
      exact ⟨Fin.elim0, fun j => j.elim0, by simp [emp]⟩
  | succ m ih =>
      obtain ⟨F, sub, hf⟩ := exists_subset_card_eq (min_le_right a E.card)
      rw [Nat.succ_mul] at size
      have rest : (E \ F).card ≤ m*a := by
        rw [card_sdiff_of_subset sub, hf]
        omega
      obtain ⟨D, fit, cover⟩ := ih (E \ F) rest
      refine ⟨Fin.cons F D, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using And.intro sub (hf.le.trans (min_le_left _ _))
        | succ j =>
          rw [Fin.cons_succ]
          exact ⟨(fit j).1.trans sdiff_subset, (fit j).2⟩
      · intro i hi
        by_cases h : i ∈ F
        · exact ⟨0, by simpa only [Fin.cons_zero] using h⟩
        obtain ⟨j, hj⟩ := cover i (mem_sdiff.mpr ⟨hi, h⟩)
        exact ⟨j.succ, by simpa only [Fin.cons_succ] using hj⟩

/-- Pack items of size at most a into b bins of capacity a, provided their
total size is at most half the aggregate capacity. An item larger than
half a bin is processed before smaller items, so a half-empty bin must
then be empty. -/
theorem pack {a b : ℕ} (U : Finset X) (w : X → ℕ) (pos : 0 < b)
    (small : ∀ x ∈ U, w x ≤ a) (total : 2 * ∑ x ∈ U, w x ≤ b*a) :
    ∃ f : X → Fin b, ∀ i, ∑ x ∈ U with f x = i, w x ≤ a := by
  induction U using Finset.induction_on_min_value w with
  | empty => exact ⟨fun _ => ⟨0, pos⟩, by simp⟩
  | insert x U hx least ih =>
      rw [sum_insert hx] at total
      have low : 2 * ∑ z ∈ U, w z ≤ b*a := by omega
      obtain ⟨f, bound⟩ := ih (fun y hy => small _ (mem_insert_of_mem hy)) low
      let bin (i : Fin b) := U.filter fun z => f z = i
      have choose : ∃ i, 2 * ∑ z ∈ bin i, w z ≤ a := by
        by_contra! h
        have more : ∑ _ : Fin b, a < ∑ i, 2 * ∑ z ∈ bin i, w z :=
          sum_lt_sum_of_nonempty ⟨⟨0, pos⟩, mem_univ _⟩ (fun i _ => h i)
        have sums : ∑ i, ∑ z ∈ bin i, w z = ∑ z ∈ U, w z :=
          sum_fiberwise_of_maps_to (g := f) (fun _ _ => mem_univ _) w
        rw [← mul_sum, sums, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at more
        exact (not_lt_of_ge low) more
      obtain ⟨i, half⟩ := choose
      have room : w x + ∑ z ∈ bin i, w z ≤ a := by
        rcases (bin i).eq_empty_or_nonempty with emp | ⟨z, hz⟩
        · simpa [emp] using small x (mem_insert_self _ _)
        have l := (least z (mem_filter.mp hz).1).trans
          (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hz)
        omega
      let g (y : X) := if y = x then i else f y
      refine ⟨g, fun j => ?_⟩
      have old : (U.filter fun z => g z = j) = bin j := by
        refine filter_congr fun z hz => ?_
        simp [g, ne_of_mem_of_not_mem hz hx]
      rw [filter_insert, old]
      by_cases he : i = j
      · subst j
        rw [ite_eq_left (by simp [g]), sum_insert (fun h => hx (mem_filter.mp h).1)]
        exact room
      · rw [ite_eq_right (by simpa [g] using he)]
        exact bound j

/-- A family of N distinct words admits a separating set of at most N−1
coordinates. Each new word can agree with at most one previous word on
the coordinates already chosen. -/
theorem separate {α : Type*} (U : Finset (I → α)) :
    ∃ R : Finset I, R.card ≤ U.card - 1 ∧
      ∀ y ∈ U, ∀ z ∈ U, (∀ i ∈ R, y i = z i) → y = z := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert y U hy ih =>
      obtain ⟨R, card, sep⟩ := ih
      rw [card_insert_of_notMem hy]
      have extend : ∃ S : Finset I, R ⊆ S ∧ S.card ≤ U.card + 1 - 1 ∧
          ∀ z ∈ U, (∀ i ∈ S, y i = z i) → False := by
        by_cases h : ∃ z ∈ U, ∀ i ∈ R, y i = z i
        · obtain ⟨z, hz, same⟩ := h
          obtain ⟨i, hi⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz hy).symm
          have pos := card_pos.mpr (show U.Nonempty from ⟨z, hz⟩)
          refine ⟨insert i R, subset_insert _ _, (card_insert_le i R).trans (by omega), ?_⟩
          intro v hv eq
          have vz := sep v hv z hz fun j hj =>
            (eq j (mem_insert_of_mem hj)).symm.trans (same j hj)
          subst v
          exact hi (eq i (mem_insert_self _ _))
        · exact ⟨R, Subset.rfl, by omega, fun z hz eq => h ⟨z, hz, eq⟩⟩
      obtain ⟨S, sub, le, fresh⟩ := extend
      refine ⟨S, le, ?_⟩
      intro v hv z hz eq
      rcases mem_insert.mp hv with e | hv' <;> rcases mem_insert.mp hz with d | hz'
      · exact e.trans d.symm
      · subst v
        exact (fresh _ hz' eq).elim
      · subst z
        exact (fresh _ hv' (fun i hi => (eq i hi).symm)).elim
      · exact sep _ hv' _ hz' (fun i hi => eq i (sub hi))

end WeakBatch

end RankingsWithoutFrequencies.Foundations.Choice
