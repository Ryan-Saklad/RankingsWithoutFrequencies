module

public import RankingsWithoutFrequencies.Foundations.Sequence.QueryTree

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Sequence

/-- An adaptive strategy of depth at most `q` on a family of oracles has at
most `card A ^ q` distinct outputs when each answer belongs to a finite
nonempty alphabet `A`. The upper bound only uses realized path lengths. -/
theorem QueryTree.card_run_image_le_card_pow {S Q A O : Type*}
    [Fintype A] [Nonempty A] [DecidableEq O]
    (oracle : S → Q → A) (targets : Finset S) (t : QueryTree Q A O) {q : ℕ}
    (budget : ∀ s ∈ targets, t.depth (oracle s) ≤ q) :
    (targets.image fun s => t.run (oracle s)).card ≤ Fintype.card A ^ q := by
  classical
  induction t generalizing targets q with
  | done o =>
    have subset : (targets.image fun s => (QueryTree.done o : QueryTree Q A O).run (oracle s)) ⊆ {o} := by
      intro o' ho
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ho
      simp
    exact (Finset.card_le_card subset).trans
      (by simpa using Nat.one_le_pow q (Fintype.card A) Fintype.card_pos)
  | ask x next ih =>
    cases q with
    | zero =>
      have empty : targets = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs => by
        have h := budget s hs
        simp [QueryTree.depth] at h
      simp [empty]
    | succ q =>
      let branch (a : A) := targets.filter fun s => oracle s x = a
      let outputs (a : A) := (branch a).image fun s => (next a).run (oracle s)
      have incl : (targets.image fun s => (QueryTree.ask x next).run (oracle s)) ⊆
          Finset.univ.biUnion outputs := by
        intro o ho
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ho
        refine Finset.mem_biUnion.mpr ⟨oracle s x, Finset.mem_univ _, ?_⟩
        exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩, rfl⟩
      have branchBound (a : A) : (outputs a).card ≤ Fintype.card A ^ q := by
        apply ih a (branch a)
        intro s hs
        obtain ⟨hs, ans⟩ := Finset.mem_filter.mp hs
        exact Nat.le_of_succ_le_succ (by simpa [QueryTree.depth, ans] using budget s hs)
      calc
        _ ≤ (Finset.univ.biUnion outputs).card := Finset.card_le_card incl
        _ ≤ ∑ a, (outputs a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : A, Fintype.card A ^ q := Finset.sum_le_sum fun a _ => branchBound a
        _ = Fintype.card A ^ (q+1) := by simp [pow_succ, Nat.mul_comm]

/-- The number of exactly recovered states is bounded by the finite answer
alphabet raised to the realized depth budget. -/
theorem QueryTree.card_correct_le_card_pow {S Q A : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (oracle : S → Q → A) (t : QueryTree Q A S) {q : ℕ}
    (budget : ∀ s, t.depth (oracle s) ≤ q) :
    (Finset.univ.filter fun s => t.run (oracle s) = s).card ≤ Fintype.card A ^ q := by
  apply (Finset.card_le_card ?_).trans (t.card_run_image_le_card_pow oracle Finset.univ fun s _ => budget s)
  intro s hs
  have h := (Finset.mem_filter.mp hs).2
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, h⟩

/-- At most two to the depth many outputs arise with Boolean answers. -/
theorem QueryTree.card_run_image_le_two_pow {S Q O : Type*} [DecidableEq O]
    (oracle : S → Q → Bool) (targets : Finset S) (t : QueryTree Q Bool O) {q : ℕ}
    (budget : ∀ s ∈ targets, t.depth (oracle s) ≤ q) :
    (targets.image fun s => t.run (oracle s)).card ≤ 2 ^ q := by
  simpa only [Fintype.card_bool] using t.card_run_image_le_card_pow oracle targets budget

/-- At most two to the depth many states are recovered with Boolean answers. -/
theorem QueryTree.card_correct_le_two_pow {S Q : Type*} [Fintype S] [DecidableEq S]
    (oracle : S → Q → Bool) (t : QueryTree Q Bool S) {q : ℕ}
    (budget : ∀ s, t.depth (oracle s) ≤ q) :
    (Finset.univ.filter fun s => t.run (oracle s) = s).card ≤ 2 ^ q := by
  simpa only [Fintype.card_bool] using t.card_correct_le_card_pow oracle budget

end RankingsWithoutFrequencies.Foundations.Sequence
