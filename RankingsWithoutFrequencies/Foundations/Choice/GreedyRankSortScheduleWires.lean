module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortScheduleStatement

@[expose] public section

/-! # Disjoint wire pairs in the greedy schedule

After each prefix, every wire is idle at every layer at or above its
recorded finish time. Consequently inserting the next comparator selects
two free wires in a layer and preserves all earlier pairs in that layer. -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

namespace SortSchedule

variable {n : ℕ} {l : SortLayer n} {i : Fin n} {c : Fin n × Fin n}

/-- Adding a comparator preserves every other idle wire. -/
theorem Idle.after_install (hi : Idle l i) (ha : i ≠ c.1) (hb : i ≠ c.2) :
    Idle (install l c) i := by
  refine ⟨by simpa [install, ha, hb] using hi.1, ?_⟩
  intro j hj
  by_cases hja : j = c.1
  · simpa only [install, ite_eq_left hja] using And.intro (Ne.symm ha) (Ne.symm hb)
  by_cases hjb : j = c.2
  · simpa only [install, ite_eq_right hja, ite_eq_left hjb] using And.intro (Ne.symm ha) (Ne.symm hb)
  simpa only [install, ite_eq_right hja, ite_eq_right hjb] using hi.2 j hj

/-- A pair of idle wires can be replaced by one comparator. A comparator
from a wire to itself acts as an idle wire. -/
theorem IsPairLayer.after_install (h : IsPairLayer l) (ha : Idle l c.1) (hb : Idle l c.2) :
    IsPairLayer (install l c) := by
  have keep (j : Fin n) (hj : l j ≠ (j, j, true)) : install l c j = l j := by
    have h1 : j ≠ c.1 := fun e => hj (by rw [e]; exact ha.1)
    have h2 : j ≠ c.2 := fun e => hj (by rw [e]; exact hb.1)
    simp [install, h1, h2]
  intro i
  by_cases hin : i = c.1 ∨ i = c.2
  · by_cases he : c.1 = c.2
    · left
      have hi : i = c.2 := hin.elim (fun e => e.trans he) id
      simp [install, hi, he]
    · right
      exact ⟨c.1, c.2, he, hin, by simp [install], by simp [install, Ne.symm he]⟩
  rcases h i with hi | ⟨a, b, hab, hi, hla, hlb⟩
  · exact Or.inl (by simp [install, not_or.mp hin |>.1, not_or.mp hin |>.2, hi])
  · exact Or.inr ⟨a, b, hab, hi, (keep a (by simp [hla, hab.symm])).trans hla,
      (keep b (by simp [hlb])).trans hlb⟩

/-- The clock of each wire is nondecreasing. -/
theorem le_depthStep (s : (Fin n → ℕ) × ℕ) (c : Fin n × Fin n) (i : Fin n) :
    s.1 i ≤ (depthStep s c).1 i := by
  simp only [depthStep, Function.update_apply, slot]
  split_ifs <;> subst_vars <;> omega

theorem schedule_append (cs : List (Fin n × Fin n)) (c : Fin n × Fin n) :
    schedule (cs ++ [c]) = advance (schedule cs) c := by
  simp only [schedule, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The schedule records exactly the clocks of the critical-path recurrence. -/
theorem schedule_clocks (cs : List (Fin n × Fin n)) :
    (schedule cs).1 = cs.foldl depthStep (fun _ => 0, 0) := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih =>
    rw [schedule_append, List.foldl_append]
    simp only [advance, ih, List.foldl_cons, List.foldl_nil]

theorem schedule_depth (cs : List (Fin n × Fin n)) :
    (schedule cs).1.2 = depth cs := by rw [schedule_clocks, depth]

/-- Every layer from the stored time onward leaves that wire untouched. -/
theorem idle_from_clock (cs : List (Fin n × Fin n)) (d : ℕ) (i : Fin n)
    (hd : (schedule cs).1.1 i ≤ d) : Idle ((schedule cs).2 d) i := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ hj => ⟨hj, hj⟩⟩
  | append_singleton cs c ih =>
    rw [schedule_append, advance] at hd ⊢
    have h := ih ((le_depthStep (schedule cs).1 c i).trans hd)
    change Idle (insertGate _ _ _ d) i
    unfold insertGate
    split
    · next he =>
      refine h.after_install ?_ ?_
      · intro hi
        subst i
        simp only [depthStep, Function.update_apply, ite_true, ite_self] at hd
        omega
      · intro hi
        subst i
        simp only [depthStep, Function.update_apply, ite_true] at hd
        omega
    · exact h

/-- Every gate of the schedule belongs to a disjoint comparison pair or
passes its wire through unchanged. -/
theorem schedule_pairLayer (cs : List (Fin n × Fin n)) (d : ℕ) :
    IsPairLayer ((schedule cs).2 d) := by
  induction cs using List.reverseRecOn with
  | nil => exact fun _ => Or.inl rfl
  | append_singleton cs c ih =>
    rw [schedule_append]
    change IsPairLayer (insertGate _ _ _ d)
    unfold insertGate
    split
    · next he =>
      refine ih.after_install (idle_from_clock _ _ _ ?_) (idle_from_clock _ _ _ ?_)
      · rw [he]; exact le_max_left _ _
      · rw [he]; exact le_max_right _ _
    · exact ih

theorem isPairLayer_of_mem {cs : List (Fin n × Fin n)} (hl : l ∈ layers cs) :
    IsPairLayer l := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hl
  exact schedule_pairLayer cs d

/-- Trimming the schedule at the critical depth gives exactly that many layers. -/
@[simp] theorem length_layers (cs : List (Fin n × Fin n)) :
    (layers cs).length = depth cs := by simp [layers]

end SortSchedule
end RankingsWithoutFrequencies.Foundations.Choice.WeakJoin
