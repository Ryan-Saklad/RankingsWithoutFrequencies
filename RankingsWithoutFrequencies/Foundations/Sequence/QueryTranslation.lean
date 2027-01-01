module

public import RankingsWithoutFrequencies.Foundations.Sequence.BinaryQueryCapacity

/-! # Translating oracle queries and answers

A large answer object may be recoverable from a small alphabet once
the question is known. The adaptive capacity bound then uses the smaller
alphabet, with no assumption on the size of the original answer type.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Sequence

/-- Replace each question by a question to a second oracle, then decode
the answer using the original question as context. -/
def translateOracle {Q R A B O : Type*} (query : Q → R) (decode : Q → B → A) :
    QueryTree Q A O → QueryTree R B O
  | .done o => .done o
  | .ask q next => .ask (query q) fun b => translateOracle query decode (next (decode q b))

/-- Translation preserves the outcome and the realized path length. -/
theorem translateOracle_run_depth {Q R A B O : Type*} (query : Q → R)
    (decode : Q → B → A) (t : QueryTree Q A O) (f : R → B) :
    (translateOracle query decode t).run f = t.run (fun q => decode q (f (query q))) ∧
    (translateOracle query decode t).depth f = t.depth (fun q => decode q (f (query q))) := by
  induction t with
  | done => exact ⟨rfl, rfl⟩
  | ask q next ih =>
    simp only [translateOracle, QueryTree.run_ask, QueryTree.depth, QueryTree.queries_ask,
      List.length_cons] at ih ⊢
    exact ⟨(ih _).1, congrArg Nat.succ (ih _).2⟩

/-- If the answer to each question is decoded from a finite symbol,
distinguishing the states requires enough symbol strings. -/
theorem QueryTree.card_le_pow_of_decodable_answers {S Q A B O : Type*}
    [Fintype S] [Fintype B] [Nonempty B] (t : QueryTree Q A O)
    (oracle : S → Q → A) (encode : S → Q → B) (decode : Q → B → A)
    (he : ∀ s q, decode q (encode s q) = oracle s q)
    (hsep : Function.Injective (fun s => t.run (oracle s))) {m : ℕ}
    (hdepth : ∀ s, t.depth (oracle s) ≤ m) :
    Fintype.card S ≤ Fintype.card B ^ m := by
  classical
  let u := translateOracle id decode t
  have sim (s : S) : u.run (encode s) = t.run (oracle s) ∧
      u.depth (encode s) = t.depth (oracle s) := by
    simpa only [id_eq, he, u] using translateOracle_run_depth id decode t (encode s)
  have hinj : Function.Injective (fun s => u.run (encode s)) :=
    fun a b hab => hsep ((sim a).1.symm.trans (hab.trans (sim b).1))
  have bound := u.card_run_image_le_card_pow encode Finset.univ (q := m)
    (fun s _ => (sim s).2.le.trans (hdepth s))
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at bound

end RankingsWithoutFrequencies.Foundations.Sequence
