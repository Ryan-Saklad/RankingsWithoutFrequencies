module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinLeaf
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchQuery

/-! # Learning a bounded short list

Deferring the continuation lets two recursive branches share the
same budget. The tree sees the first branch's actual transcript before
choosing a continuation for the second.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {w : X → I → Bool} {P : X → Prop} {W : Set (Finset X)}
    {E L : Finset I} {D : Fin 7 → Finset I} {t : ℕ}

theorem Settled.join {i : I} (big : Split w P i W t)
    (left : Settled w (fun x => P x ∧ w x i = false) L W t)
    (right : Settled w (fun x => P x ∧ w x i = true) L W t) : Settled w P L W t := by
  obtain ⟨p, hp⟩ := left
  obtain ⟨q, hq⟩ := right
  refine ⟨(p.1 ∪ q.1, p.2 ∪ q.2), fun A ha => ?_⟩
  apply combine (big A ha false) (big A ha true)
  · rw [side_eq]
    exact hp A ha
  · rw [side_eq]
    exact hq A ha

/-- Solve a cell before proceeding to an arbitrary continuation. For
every compatible population the continuation retains at least the initial
budget less that population's charge for the current cell. -/
theorem resolve {O : Type*} [Nonempty O] (good : Finset X → O → Prop)
    (blocks : Blocks L D t) (ht : 512 ≤ t) (n : ℕ) (path : Path w P E W t)
    (pay : ∀ A ∈ W, price t (cell P A).card ≤ n)
    (finish : ∀ U ⊆ W, ∀ k ≤ n, Settled w P L U t →
      (∀ A ∈ U, n ≤ k + price t (cell P A).card) → Solves w U good t k) :
    Solves w W good t n := by
  induction n using Nat.strong_induction_on generalizing W P E with
  | ind n ih =>
    by_cases ne : W.Nonempty
    case neg => exact Solves.constant (Classical.arbitrary _) fun A ha => (ne ⟨A, ha⟩).elim
    obtain ⟨A₀, a₀⟩ := ne
    have enough := (price_min _ _).trans (pay A₀ a₀)
    obtain ⟨cost, legal⟩ := pairs_fit blocks ht (path.depth ⟨A₀, a₀⟩)
    apply Solves.round (pairQueries D E) legal (k := n-50) (by omega)
    intro A ha
    let V := {B | B ∈ W ∧ Agree w (pairQueries D E) A B}
    have sub : V ⊆ W := fun _ h => h.1
    have av : A ∈ V := ⟨ha, fun _ _ => rfl⟩
    have here := path.mono sub
    rcases split_or_leaf blocks ht here av (fun _ h => h.2) with
      ⟨i, big⟩ | ⟨Q, len, width, settled⟩
    · let branch (b : Bool) := fun x => P x ∧ w x i = b
      have cut (B) (hb : B ∈ V) :
          50 + price t (cell (branch false) B).card + price t (cell (branch true) B).card ≤
            price t (cell P B).card := by
        have h := price_split (big B hb false) (big B hb true)
        rw [side_card, side_eq, side_eq] at h
        exact h
      refine ih (n-50) (by omega) (here.branch big false) ?_ ?_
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
    · apply Solves.round Q width (k := n-450) (by omega)
      intro B hb
      exact finish {C | C ∈ V ∧ Agree w Q B C} (fun _ h => sub h.1) (n-450) (by omega)
        (settled B hb)
        fun C _ => by have := price_min t (cell P C).card; omega

end WeakJoin

open WeakJoin

/-- Up to 3t tests can be relearned with at most 28 candidate additions,
uniformly in the number of distinct projected profiles. -/
theorem weakJoinShort {X I : Type*} : WeakJoinShort X I := by
  intro w t L ht hL
  obtain ⟨D, parts⟩ := make_blocks hL
  let P := fun _ : X => True
  have all (A : Finset X) : cell P A = A := by simp [cell, P]
  have path : Path w P ∅ {A | A.card ≤ 2*t} t := by
    refine ⟨fun _ _ _ _ => trivial, ?_⟩
    intro A ha
    simpa [all] using (show A.card ≤ 2*t from ha)
  refine resolve _ parts ht _ path ?_ ?_
  · intro A ha
    rw [all]
    exact price_max ha
  intro U sub k _ settled _
  obtain ⟨p, hp⟩ := settled
  refine Solves.constant p ?_
  intro A ha
  have h := hp A ha
  rw [all] at h
  exact ⟨h.1, h.2.1, h.2.2.trans (slots_bound (sub ha))⟩

end RankingsWithoutFrequencies.Foundations.Choice
