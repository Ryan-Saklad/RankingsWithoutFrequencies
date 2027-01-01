module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeStatement
public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTranslation

/-! # Counting on a family with at most one variable outcome per test -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.WeakBatch

open Finset RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

variable {X I C J : Type*} {w : X → I → Bool}

/-- A code on the queried coordinates suffices when at most one bit is
needed to specify each column of the answer table. The same fixed population
may be appended to every member of the family. -/
theorem column_code [Fintype J] (r : C → J → X) (P : Finset X)
    (bit : ∀ i, ∃ f : C → Bool, ∀ c d, f c = f d →
      ∀ j, w (r c j) i = w (r d j) i) (S : Finset I) :
    ∃ u : C → (↥S → Bool), ∀ c d, u c = u d →
      reply w (P ∪ univ.image (r c)) S = reply w (P ∪ univ.image (r d)) S := by
  choose f stable using bit
  let u (c : C) (i : ↥S) := f i c
  have step (c d : C) (eq : u c = u d) :
      reply w (P ∪ univ.image (r c)) S ⊆ reply w (P ∪ univ.image (r d)) S := by
    rintro a ⟨x,hx,fit⟩
    rcases mem_union.mp hx with fixed|vary
    · exact ⟨x,mem_union_left _ fixed,fit⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp vary
      refine ⟨r d j,mem_union_right _ (mem_image_of_mem _ hj),fun i hi => ?_⟩
      exact (stable i c d (congrFun eq ⟨i,hi⟩) j).symm.trans (fit i hi)
  exact ⟨u,fun c d eq => Set.Subset.antisymm (step c d eq) (step d c eq.symm)⟩

/-- The number of correct inputs on any injective family admitting one-bit
codes per coordinate is at most 2^(qt). Only the realized paths on the
hard family have to meet the query budgets. -/
theorem count_success [Fintype C] (P : C → Finset X) (inj : Function.Injective P)
    (codes : ∀ S : Finset I, ∃ u : C → (↥S → Bool), ∀ c d, u c = u d →
      reply w (P c) S = reply w (P d) S)
    (t q : ℕ) (T : QueryTree (Finset I) (Set (I → Bool)) (Finset X))
    (fit : ∀ c, T.depth (reply w (P c)) ≤ q ∧ ∀ S ∈ T.queries (reply w (P c)), S.card ≤ t) :
    ((univ.image P).filter fun A => T.run (reply w A) = A).card ≤ 2^(q*t) := by
  let cut (c : C) (S : Finset I) : Set (I → Bool) :=
    if S.card ≤ t then reply w (P c) S else ∅
  have agree (c : C) (S : Finset I) (mem : S ∈ T.queries (reply w (P c))) :
      reply w (P c) S = cut c S := by simp [cut,(fit c).2 S mem]
  have encode (S : Finset I) : ∃ u : C → (Fin t → Bool),
      ∀ c d, u c = u d → cut c S = cut d S := by
    by_cases small : S.card ≤ t
    · obtain ⟨v,hv⟩ := codes S
      obtain ⟨e⟩ : Nonempty ((↥S → Bool) ↪ (Fin t → Bool)) := by
        apply Function.Embedding.nonempty_of_card_le
        simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide) small
      exact ⟨fun c => e (v c),fun c d h => by
        simpa only [cut,ite_eq_left small] using hv c d (e.injective h)⟩
    · exact ⟨fun _ _ => false,fun c d _ => by simp [cut,small]⟩
  choose u hu using encode
  let dec (S : Finset I) (z : Fin t → Bool) :=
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
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul,
    Nat.mul_comm t q] at bound
  exact bound

end RankingsWithoutFrequencies.Foundations.Choice.WeakBatch
