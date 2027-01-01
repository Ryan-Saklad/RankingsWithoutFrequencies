module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotStatement

@[expose] public section

/-! # Simultaneous pivot selection with a smaller budget -/

namespace RankingsWithoutFrequencies.Foundations.Choice

/-- At most three halves of the nominal pivot budget suffice to leave at most
`n/m^3` blocks of size `m` unhit per word and scale, where `n` counts all names. -/
def SparsePivotsImproved (α σ : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ {k b : ℕ} (W : Finset σ) (B : σ → ℕ → Finset (Finset α)),
    40 ≤ b → Fintype.card α ≤ b*k → W.card ≤ Fintype.card α →
    (∀ w ∈ W, ∀ i, (B w i : Set (Finset α)).PairwiseDisjoint id) →
    (∀ w ∈ W, ∀ i, ∀ A ∈ B w i, A.card = 2^i*b^2) →
    ∃ P : Finset α, 2 * P.card ≤ 3 * k ∧ ∀ w ∈ W, ∀ i : ℕ,
      ((B w i).filter (fun A => Disjoint A P)).card * (2^i*b^2)^3 ≤ Fintype.card α

end RankingsWithoutFrequencies.Foundations.Choice
