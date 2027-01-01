module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeCount

@[expose] public section

/-! # Counting successful weak-query paths with a finite reply alphabet -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakBatch

open Finset RankingsWithoutFrequencies.Foundations.Sequence

/-- If replies on the family can be encoded by a letter of B for each
legal query, at most |B|^q inputs in the family can be recovered correctly.
Only the realized paths on the family have to meet the budgets. -/
theorem count_answer_codes {X I C B : Type*} [DecidableEq X] [Fintype C]
    [Fintype B] [Nonempty B] {w : X → I → Bool}
    (P : C → Finset X) (inj : Function.Injective P) (t q : ℕ)
    (codes : ∀ S : Finset I, S.card ≤ t → ∃ u : C → B, ∀ c d, u c = u d →
      reply w (P c) S = reply w (P d) S)
    (T : QueryTree (Finset I) (Set (I → Bool)) (Finset X))
    (fit : ∀ c, T.depth (reply w (P c)) ≤ q ∧ ∀ S ∈ T.queries (reply w (P c)), S.card ≤ t) :
    ((univ.image P).filter fun A => T.run (reply w A) = A).card ≤ Fintype.card B ^ q := by
  classical
  let cut (c : C) (S : Finset I) : Set (I → Bool) :=
    if S.card ≤ t then reply w (P c) S else ∅
  have agree (c : C) (S : Finset I) (mem : S ∈ T.queries (reply w (P c))) :
      reply w (P c) S = cut c S := by simp [cut,(fit c).2 S mem]
  have encode (S : Finset I) : ∃ u : C → B, ∀ c d, u c = u d → cut c S = cut d S := by
    by_cases small : S.card ≤ t
    · simpa only [cut,ite_eq_left small] using codes S small
    · exact ⟨fun _ => Classical.arbitrary B, fun c d _ => by simp [cut,small]⟩
  choose u hu using encode
  let dec (S : Finset I) (z : B) :=
    if h : ∃ c, u S c = z then cut h.choose S else ∅
  have exactDec (c : C) (S : Finset I) : dec S (u S c) = cut c S := by
    have h : ∃ d, u S d = u S c := ⟨c,rfl⟩
    rw [show dec S (u S c) = cut h.choose S from dite_eq_left h]
    exact hu S _ _ h.choose_spec
  let good := univ.filter fun c => T.run (reply w (P c)) = P c
  have correct (c : ↥good) : T.run (cut c.1) = P c.1 :=
    (T.run_congr _ _ (agree c.1)).symm.trans (mem_filter.mp c.2).2
  have budget (c : ↥good) : T.depth (cut c.1) ≤ q := by
    rw [QueryTree.depth,← T.queries_congr _ _ (agree c.1)]
    exact (fit c.1).1
  have bound := T.card_le_pow_of_decodable_answers (fun c : ↥good => cut c.1)
    (fun c S => u S c.1) dec (fun c => exactDec c.1)
    (fun c d h => Subtype.ext (inj ((correct c).symm.trans (h.trans (correct d))))) budget
  rw [filter_image,card_image_of_injective _ inj]
  rw [Fintype.card_coe] at bound
  exact bound

end RankingsWithoutFrequencies.Foundations.Choice.WeakBatch
