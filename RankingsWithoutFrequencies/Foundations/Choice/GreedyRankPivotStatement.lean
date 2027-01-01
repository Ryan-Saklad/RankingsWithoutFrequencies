module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! # One set of pivots for many ordered block families -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- For at most as many words as names, choose at most `2*k` pivots simultaneously
for every word and dyadic scale. Each block has `2^i*b^2` names, with disjointness
required only within the same word and scale. The number of blocks of size `m`
missed there is at most twice the number of names divided by `m^3`. -/
def SparsePivots (α σ : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ {k b : ℕ} (W : Finset σ) (B : σ → ℕ → Finset (Finset α)),
    40 ≤ b → Fintype.card α ≤ b*k → W.card ≤ Fintype.card α →
    (∀ w ∈ W, ∀ i, (B w i : Set (Finset α)).PairwiseDisjoint id) →
    (∀ w ∈ W, ∀ i, ∀ A ∈ B w i, A.card = 2^i*b^2) →
    ∃ P : Finset α, P.card ≤ 2*k ∧ ∀ w ∈ W, ∀ i : ℕ,
      ((B w i).filter (fun A => Disjoint A P)).card * (2^i*b^2)^3 ≤ 2 * Fintype.card α

end RankingsWithoutFrequencies.Foundations.Choice
