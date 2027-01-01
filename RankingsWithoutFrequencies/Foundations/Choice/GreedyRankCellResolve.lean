module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCellBudget
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCellPacking
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankCellPairs
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinShort

@[expose] public section

/-! # Reading each cell within the budget of every compatible population -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*} {w : X → I → Bool} {P : X → Prop}
    {W : Set (Finset X)} {E L : Finset I} {D : Fin 7 → Finset I} {t : ℕ}

/-- Choose a witness with smallest compatible cell. Its conditional
selector cost can be charged against every possible true population. -/
theorem packed_split_or_leaf (blocks : Blocks L D t) (ht : 232 ≤ t)
    (path : PackedPath w P E W t) (ne : W.Nonempty)
    (agrees : ∀ A ∈ W, ∀ B ∈ W, Agree w (unorderedQueries D E) A B) :
    (∃ i, Split w P i W (packingIndex t)) ∨
    ∃ Q : Finset (Finset I), (∀ C ∈ W, 21 + Q.card ≤ cellBudget t (cell P C).card) ∧
      (∀ S ∈ Q, S.card ≤ t) ∧
      ∀ B ∈ W, Settled w P L {C | C ∈ W ∧ Agree w Q B C} (packingIndex t) := by
  have found : ∃ n, ∃ A ∈ W, (cell P A).card = n := by
    obtain ⟨A,ha⟩ := ne
    exact ⟨_,A,ha,rfl⟩
  obtain ⟨A,ha,eq⟩ := Nat.find_spec found
  have least (C) (hc : C ∈ W) : (cell P A).card ≤ (cell P C).card :=
    eq.trans_le (Nat.find_min' found ⟨C,hc,rfl⟩)
  by_cases h : ∃ i ∈ L, ∀ b, 7*t/16 < score w D (side w i b (cell P A))
  · obtain ⟨i, hi, high⟩ := h
    refine Or.inl ⟨i, fun B hb b => packing_size (w := w) (D := D) ?_⟩
    exact (high b).trans_le ((unordered_seen path.loc (agrees A ha B hb)).score_side blocks hi b)
  right
  let g (i) := decide (score w D (side w i false (cell P A)) ≤ 7*t/16)
  have light : ∀ i ∈ L, ∀ b ≠ g i, score w D (side w i b (cell P A)) ≤ 7*t/16 := by
    intro i hi b diff
    by_cases low : score w D (side w i false (cell P A)) ≤ 7*t/16
    · have : b = false := by simpa [g, low] using diff
      exact this.symm ▸ low
    have : b = true := by simpa [g, low] using diff
    subst b
    exact le_of_not_gt (fun high => h ⟨i, hi, by
      rintro (_ | _)
      · exact lt_of_not_ge low
      · exact high⟩)
  obtain ⟨Q, bound, fit, transfer⟩ :=
    packed_leaf_queries blocks ht (path.depth ⟨A,ha⟩) path.loc (cell P A) g light
  refine ⟨Q, ?_, fit, fun B hb => ?_⟩
  · intro C hc
    exact (Nat.add_le_add_left (bound.trans (Nat.add_le_add_left
      (Nat.div_le_div_right (Nat.mul_le_mul_left 192 (least C hc))) _)) _).trans
        (cellBudget_leaf _ _)
  let v : ↥L → Bool := fun i => g i.1
  have paired (C) (hc : C ∈ W) : Paired w D (cell P C) (cell P A) :=
    unordered_seen path.loc (agrees C hc A ha)
  refine ⟨((profiles w L (cell P B)).erase v, {v}), ?_⟩
  rintro C ⟨hc, eq⟩
  refine ⟨transfer B C (paired B hb) (paired C hc) eq, ?_, ?_⟩
  · intro p hp
    by_cases hit : p = v
    · exact mem_union_right _ (mem_singleton.mpr hit)
    have back := transfer C B (paired C hc) (paired B hb) (fun S hs => (eq S hs).symm)
    exact mem_union_left _ (mem_erase.mpr ⟨hit, back (mem_erase.mpr ⟨hit, hp⟩)⟩)
  · simpa using (show 1 ≤ slots (packingIndex t) (cell P C).card from le_max_left _ _)

/-- Solve a cell before proceeding to an arbitrary continuation. For
every compatible population the continuation retains at least the initial
budget less that population's charge for the current cell. -/
theorem resolve_packed {O : Type*} [Nonempty O] (good : Finset X → O → Prop)
    (blocks : Blocks L D t) (ht : 232 ≤ t) (n : ℕ) (path : PackedPath w P E W t)
    (pay : ∀ A ∈ W, cellBudget t (cell P A).card ≤ n)
    (finish : ∀ U ⊆ W, ∀ k ≤ n, Settled w P L U (packingIndex t) →
      (∀ A ∈ U, n ≤ k + cellBudget t (cell P A).card) → Solves w U good t k) :
    Solves w W good t n := by
  induction n using Nat.strong_induction_on generalizing W P E with
  | ind n ih =>
    by_cases ne : W.Nonempty
    case neg => exact Solves.constant (Classical.arbitrary _) fun A ha => (ne ⟨A, ha⟩).elim
    obtain ⟨A₀, a₀⟩ := ne
    have enough := (cellBudget_leaf _ _).trans (pay A₀ a₀)
    have room : 21 ≤ n := (Nat.le_add_right 21 _).trans enough
    obtain ⟨cost, legal⟩ := unordered_fit blocks ht (path.depth ⟨A₀, a₀⟩)
    apply Solves.round (unorderedQueries D E) legal (k := n-21) (by omega)
    intro A ha
    let V := {B | B ∈ W ∧ Agree w (unorderedQueries D E) A B}
    have sub : V ⊆ W := fun _ h => h.1
    have av : A ∈ V := ⟨ha, fun _ _ => rfl⟩
    have here := path.mono sub
    have consistent (B) (hb : B ∈ V) (C) (hc : C ∈ V) :
        Agree w (unorderedQueries D E) B C :=
      fun S hs => (hb.2 S hs).symm.trans (hc.2 S hs)
    rcases packed_split_or_leaf blocks ht here ⟨A,av⟩ consistent with
      ⟨i, big⟩ | ⟨Q, len, width, settled⟩
    · let branch (b : Bool) := fun x => P x ∧ w x i = b
      have cut (B) (hb : B ∈ V) :
          21 + cellBudget t (cell (branch false) B).card + cellBudget t (cell (branch true) B).card ≤
            cellBudget t (cell P B).card := by
        have h := cellBudget_split (by omega) (big B hb false) (big B hb true)
        rw [side_card, side_eq, side_eq] at h
        exact h
      refine ih (n-21) (by omega) (here.branch big false) ?_ ?_
      · intro B hb
        have h := cut B hb
        have := pay B (sub hb)
        unfold branch at h
        omega
      intro U su k hk left leftBudget
      refine ih k (by omega) ((here.branch big true).mono su) ?_ ?_
      · intro B hb
        have h := cut B (su hb)
        have h₁ := pay B (sub (su hb))
        have h₂ := leftBudget B hb
        unfold branch at h
        omega
      intro Z sz r hr right rightBudget
      apply finish Z (sz.trans (su.trans sub)) r (by omega)
      · obtain ⟨p, hp⟩ := left
        exact Settled.join (fun B hb => big B (su (sz hb)))
          ⟨p, fun B hb => hp B (sz hb)⟩ right
      · intro B hb
        have h := cut B (su (sz hb))
        have h₁ := leftBudget B (sz hb)
        have h₂ := rightBudget B hb
        unfold branch at h
        omega
    · have fits := (len A av).trans (pay A ha)
      apply Solves.round Q width (k := n-21-Q.card) (by omega)
      intro B hb
      refine finish {C | C ∈ V ∧ Agree w Q B C} (fun _ h => sub h.1)
        (n-21-Q.card) (by omega) (settled B hb) ?_
      intro C hc
      have := len C hc.1
      omega

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
