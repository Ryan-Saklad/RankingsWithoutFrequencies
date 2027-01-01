module

public import RankingsWithoutFrequencies.Foundations.Choice.IntegralRankFlowStatement
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMass
public import RankingsWithoutFrequencies.Foundations.Choice.Winners

@[expose] public section

/-! A strict ranking is a unit path in the Boolean lattice. Integral flows are
exhausted by successively selecting and removing such paths. This is the integral
version of the flow construction in Fiorini (2004), *A short proof of a theorem of Falmagne*. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem lowerSet_eq_insert_of_min (r : Equiv.Perm V) (A : Finset V) {i : V}
    (hi : i ∉ A) (hmin : ∀ j ∉ A, r i ≤ r j)
    (hA : StrictTop (fun x => OrderDual.toDual (r x)) A) :
    rankLowerSet r i = insert i A := by
  ext j
  rw [mem_rankLowerSet, mem_insert]
  constructor
  · intro hj
    by_cases hmem : j ∈ A
    · exact Or.inr hmem
    · exact Or.inl (r.injective (le_antisymm hj (hmin j hmem)))
  · rintro (rfl | hj)
    · exact le_rfl
    · exact (hA j hj i hi).le

private theorem lowerSet_is_bottom (r : Equiv.Perm V) (i : V) :
    StrictTop (fun x => OrderDual.toDual (r x)) (rankLowerSet r i) := by
  intro a ha b hb
  change r a < r b
  exact lt_of_le_of_lt ((mem_rankLowerSet r i a).1 ha)
    (lt_of_not_ge (fun h => hb ((mem_rankLowerSet r i b).2 h)))

private theorem rankPathEdge_incoming (r : Equiv.Perm V) (A : Finset V) :
    (∑ i, rankPathEdge r i A) =
      if StrictTop (fun x => OrderDual.toDual (r x)) A ∧ A.Nonempty then 1 else 0 := by
  by_cases h : StrictTop (fun x => OrderDual.toDual (r x)) A ∧ A.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image A r h.2
    have lower : rankLowerSet r i = A := by
      ext j
      rw [mem_rankLowerSet]
      exact ⟨fun hj => by_contra (fun hm => (not_le_of_gt (h.1 i hi j hm)) hj), hmax j⟩
    rw [ite_eq_left h, sum_eq_single i]
    · simp [rankPathEdge, lower]
    · intro j _ hji
      exact ite_eq_right (fun hj => hji (rankLowerSet_injective r (hj.trans lower.symm)))
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i _
    refine ite_eq_right fun hi => h ⟨?_, i, ?_⟩
    · rw [← hi]
      exact lowerSet_is_bottom r i
    · rw [← hi, mem_rankLowerSet]

private theorem rankPathEdge_outgoing (r : Equiv.Perm V) (A : Finset V) :
    rankFlowOutgoing (rankPathEdge r) A =
      if StrictTop (fun x => OrderDual.toDual (r x)) A ∧ A ≠ univ then 1 else 0 := by
  have step_min {i : V} (hi : i ∉ A) (h : rankLowerSet r i = insert i A) :
      ∀ j ∉ A, r i ≤ r j := by
    intro j hj
    by_contra hlt
    have hm := h ▸ (mem_rankLowerSet r i j).2 (le_of_lt (lt_of_not_ge hlt))
    rcases mem_insert.1 hm with rfl | hm
    · exact hlt le_rfl
    · exact hj hm
  unfold rankFlowOutgoing
  by_cases good : StrictTop (fun x => OrderDual.toDual (r x)) A ∧ A ≠ univ
  · have hn : (univ.filter (· ∉ A)).Nonempty := by
      obtain ⟨i, -, hi⟩ := exists_of_ssubset (ssubset_univ_iff.2 good.2)
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image _ r hn
    have hi' := (mem_filter.1 hi).2
    have lower := lowerSet_eq_insert_of_min r A hi'
      (fun j hj => hmin j (mem_filter.2 ⟨mem_univ _, hj⟩)) good.1
    rw [ite_eq_left good, sum_eq_single i]
    · simp [rankPathEdge, lower]
    · intro j hj hji
      refine ite_eq_right fun h => hji (r.injective (le_antisymm ?_ ?_))
      · exact step_min ((mem_filter.1 hj).2) h i hi'
      · exact hmin j hj
    · exact fun hm => (hm hi).elim
  · rw [ite_eq_right good]
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.1 hi).2
    refine ite_eq_right fun lower => good ⟨?_, fun hu => hi' (hu ▸ mem_univ i)⟩
    intro a ha b hb
    change r a < r b
    have hai : r a ≤ r i := (mem_rankLowerSet r i a).1 (lower ▸ mem_insert_of_mem ha)
    have hai' : r a ≠ r i := fun h => hi' (r.injective h ▸ ha)
    exact lt_of_lt_of_le (lt_of_le_of_ne hai hai') (step_min hi' lower b hb)

/-- A single strict ranking is a unit flow from the empty set to the full set. -/
theorem rankPathEdge_integralFlow (r : Equiv.Perm V) : IntegralRankFlow (rankPathEdge r) 1 := by
  constructor
  · intro i A hi
    have hmem : i ∈ rankLowerSet r i := (mem_rankLowerSet r i i).2 le_rfl
    have hn : rankLowerSet r i ≠ A := fun h => hi (h ▸ hmem)
    simp [rankPathEdge, hn]
  · intro A
    rw [rankPathEdge_incoming, rankPathEdge_outgoing]
    by_cases he : A = ∅
    · subst A
      by_cases hu : (∅ : Finset V) = univ <;> simp [hu, StrictTop]
    by_cases hu : A = univ
    · subst A
      simp [he, Finset.nonempty_iff_ne_empty, StrictTop]
    · simp [he, hu, Finset.nonempty_iff_ne_empty]

/-- Enlarge the bottom set of a strict ranking by one element, keeping every
previous lower set fixed. This extends a partial ascending path by one edge. -/
theorem extend_rank_bottom (r : Equiv.Perm V) (A : Finset V) {i : V}
    (hi : i ∉ A) (hA : StrictTop (fun x => OrderDual.toDual (r x)) A) :
    ∃ q : Equiv.Perm V, StrictTop (fun x => OrderDual.toDual (q x)) (insert i A) ∧
      rankLowerSet q i = insert i A ∧ ∀ a ∈ A, rankLowerSet q a = rankLowerSet r a := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image (univ.filter (· ∉ A)) r
    ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have hj' := (mem_filter.1 hj).2
  let s := Equiv.swap i j
  let q := r * s
  have fixed {a : V} (ha : a ∈ A) : s a = a :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ ha)) (fun h => hj' (h ▸ ha))
  have outside {b : V} (hb : b ∉ A) : s b ∉ A := by
    intro hm
    have h := fixed hm
    rw [show s (s b) = b by simp [s]] at h
    exact hb (h ▸ hm)
  have rank_fixed {a : V} (ha : a ∈ A) : q a = r a := congrArg r (fixed ha)
  have low : StrictTop (fun x => OrderDual.toDual (q x)) A := by
    intro a ha b hb
    change q a < r (s b)
    rw [rank_fixed ha]
    exact hA a ha (s b) (outside hb)
  have least (b : V) (hb : b ∉ A) : q i ≤ q b := by
    change r (s i) ≤ r (s b)
    rw [show s i = j from Equiv.swap_apply_left _ _]
    exact hmin _ (mem_filter.2 ⟨mem_univ _, outside hb⟩)
  refine ⟨q, ?_, lowerSet_eq_insert_of_min q A hi least low, ?_⟩
  · intro a ha b hb
    change q a < q b
    have hb' : b ∉ A := fun h => hb (mem_insert_of_mem h)
    rcases mem_insert.1 ha with rfl | ha'
    · exact lt_of_le_of_ne (least b hb') (fun h => hb (mem_insert.2 (Or.inl (q.injective h).symm)))
    · exact low a ha' b hb'
  · intro a ha
    ext b
    simp only [mem_rankLowerSet]
    by_cases hb : b ∈ A
    · rw [rank_fixed ha, rank_fixed hb]
    · exact iff_of_false (not_le_of_gt (low a ha b hb)) (not_le_of_gt (hA a ha b hb))

/-- Every positive integral ranking flow supports an entire strict ranking. -/
theorem positive_rank_path (f : V → Finset V → ℕ) {K : ℕ}
    (h : IntegralRankFlow f K) (hK : 0 < K) : ∃ r : Equiv.Perm V,
      ∀ i, 0 < f i (rankLowerSet r i) := by
  have grow (A : Finset V) : ∀ r : Equiv.Perm V,
      StrictTop (fun x => OrderDual.toDual (r x)) A →
      (∀ i ∈ A, 0 < f i (rankLowerSet r i)) →
      (A = ∅ ∨ ∃ i, 0 < f i A) →
      ∃ q : Equiv.Perm V, ∀ i, 0 < f i (rankLowerSet q i) := by
    refine Finset.strongDownwardInductionOn A (n := Fintype.card V) ?_ (card_le_univ _)
    intro S ih _ r hS used active
    by_cases top : S = univ
    · exact ⟨r, fun i => used i (top ▸ mem_univ i)⟩
    have hb := h.balance S
    rw [ite_eq_right top, add_zero] at hb
    have outgoing : rankFlowOutgoing f S ≠ 0 := by
      rcases active with he | ⟨i, hi⟩
      · rw [← hb, ite_eq_left he]
        omega
      · have hl := single_le_sum (f := fun j => f j S) (fun j _ => Nat.zero_le _) (mem_univ i)
        rw [← hb]
        omega
    obtain ⟨i, hi, hpos⟩ := exists_ne_zero_of_sum_ne_zero outgoing
    have hin := (mem_filter.1 hi).2
    obtain ⟨q, hq, next, keep⟩ := extend_rank_bottom r S hin hS
    refine ih (card_le_univ _) (ssubset_insert hin) q hq ?_ (Or.inr ⟨i, Nat.pos_of_ne_zero hpos⟩)
    intro a ha
    rcases mem_insert.1 ha with rfl | old
    · exact next.symm ▸ Nat.pos_of_ne_zero hpos
    · rw [keep a old]
      exact used a old
  exact grow ∅ (Equiv.refl _) (by simp [StrictTop]) (by simp) (Or.inl rfl)

/-- A zero-value integral ranking flow vanishes on every edge. -/
theorem rank_flow_value_zero (f : V → Finset V → ℕ) (h : IntegralRankFlow f 0) :
    ∀ A i, f i A = 0 := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro i
    by_cases hi : i ∈ A
    · have bal := h.balance (A.erase i)
      have incoming : (∑ j, f j (A.erase i)) = 0 := sum_eq_zero fun j _ => ih _ (erase_ssubset hi) j
      have zero_out : rankFlowOutgoing f (A.erase i) = 0 := by
        simpa only [incoming, ite_self, add_zero] using bal.symm
      have bound := single_le_sum (f := fun j => f j (insert j (A.erase i)))
        (fun j _ => Nat.zero_le _) (show i ∈ univ.filter (· ∉ A.erase i) by simp)
      change f i (insert i (A.erase i)) ≤ rankFlowOutgoing f (A.erase i) at bound
      rw [zero_out, insert_erase hi] at bound
      exact Nat.eq_zero_of_le_zero bound
    · exact h.zero_of_notMem i A hi

/-- Any prescribed positive ranking path can be removed once, preserving flow
balance and lowering the integral value by one. -/
theorem IntegralRankFlow.take_path {K : ℕ} {f : V → Finset V → ℕ}
    (h : IntegralRankFlow f (K + 1)) (r : Equiv.Perm V)
    (positive : ∀ i, 0 < f i (rankLowerSet r i)) :
    ∃ rest : V → Finset V → ℕ, IntegralRankFlow rest K ∧
      ∀ i A, rest i A + rankPathEdge r i A = f i A := by
  let rest (i : V) (A : Finset V) := f i A - rankPathEdge r i A
  have split (i : V) (A : Finset V) : rest i A + rankPathEdge r i A = f i A := by
    apply Nat.sub_add_cancel
    by_cases he : rankLowerSet r i = A
    · simpa [rankPathEdge, he] using he ▸ positive i
    · simp [rankPathEdge, he]
  have unit := rankPathEdge_integralFlow r
  have subflow : IntegralRankFlow rest K := by
    constructor
    · intro i A hi
      simp [rest, h.zero_of_notMem i A hi]
    · intro A
      have incoming : (∑ i, rest i A) + ∑ i, rankPathEdge r i A = ∑ i, f i A := by
        simp only [← sum_add_distrib, split]
      have outgoing : rankFlowOutgoing rest A + rankFlowOutgoing (rankPathEdge r) A =
          rankFlowOutgoing f A := by
        simp only [rankFlowOutgoing, ← sum_add_distrib, split]
      have full := h.balance A
      have one := unit.balance A
      rw [← incoming, ← outgoing] at full
      have split_indicator (P : Prop) [Decidable P] :
          (if P then K + 1 else 0) = (if P then K else 0) + (if P then 1 else 0) := by
        by_cases hp : P <;> simp [hp]
      rw [split_indicator (A = ∅), split_indicator (A = univ)] at full
      omega
  exact ⟨rest, subflow, split⟩

/-- An integral flow of value `K` decomposes into `K` strict rankings. -/
theorem integralRankFlow_decomposition : IntegralRankFlowDecomposition V := by
  intro f K h
  induction K generalizing f with
  | zero => exact ⟨Fin.elim0, fun i A => by simp [rank_flow_value_zero f h A i]⟩
  | succ K ih =>
    obtain ⟨r, positive⟩ := positive_rank_path f h (Nat.succ_pos K)
    obtain ⟨rest, subflow, split⟩ := h.take_path r positive
    obtain ⟨ranks, hranks⟩ := ih rest subflow
    refine ⟨Fin.cons r ranks, fun i A => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hranks]
    rw [Nat.add_comm, split]

end RankingsWithoutFrequencies.Foundations.Choice
