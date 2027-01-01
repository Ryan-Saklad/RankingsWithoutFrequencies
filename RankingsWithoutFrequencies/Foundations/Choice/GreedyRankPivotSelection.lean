module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotImprovedStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotCoins
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankPivotScore

@[expose] public section

/-! # A deterministic pivot set for all the observed words

The selected set uses the block families alone. At most one pivot decision is
needed per name in any enumeration without repetitions. The bounds apply to all
words simultaneously, and allow families from different words to overlap.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

variable {α σ : Type*} [Fintype α] [DecidableEq α]

namespace PivotSelection

/-- Use omission probability `1-1/b` initially and fix each omission bit to
the value giving the smaller conditional score, in the order `L`. -/
noncomputable def choose (W : Finset σ) (B : σ → ℕ → Finset (Finset α)) (b : ℕ)
    (L : List α) : Finset α :=
  names (bits (fixBits (score W B b) (fun _ => 1-1/(b:ℝ)) L))

/-- Every ordering covering the names gives the same simultaneous bounds.
Neither an underlying ranking nor its order outside the blocks is needed. -/
theorem choose_spec {k b : ℕ} (W : Finset σ) (B : σ → ℕ → Finset (Finset α))
    (hb : 40 ≤ b) (hn : Fintype.card α ≤ b*k) (hw : W.card ≤ Fintype.card α)
    (hd : ∀ w ∈ W, ∀ i, (B w i : Set (Finset α)).PairwiseDisjoint id)
    (hs : ∀ w ∈ W, ∀ i, ∀ A ∈ B w i, A.card = 2^i*b^2)
    (L : List α) (hL : ∀ a, a ∈ L) :
    let P := choose W B b L
    2 * P.card ≤ 3 * k ∧ ∀ w ∈ W, ∀ i : ℕ,
      ((B w i).filter (fun A => Disjoint A P)).card * (2^i*b^2)^3 ≤ Fintype.card α := by
  have h := (fixing_le_mean (score W B b) (fun _ => omission_rate hb) hL).trans
    (initial_score_le W B hb hw hd hs)
  exact ⟨names_of_score W B hb hn _ h, misses_of_score W B hb hd hs _ h⟩

end PivotSelection

/-- One deterministic set meets the stronger bounds on both the number of
pivots and the number of missed blocks at every dyadic scale. -/
theorem exists_sparse_pivots_improved : SparsePivotsImproved α σ := by
  intro k b W B hb hn hw hd hs
  let L := (Finset.univ : Finset α).toList
  exact ⟨PivotSelection.choose W B b L,
    PivotSelection.choose_spec W B hb hn hw hd hs L (fun a => by simp [L])⟩

/-- The common pivot budget of `2*k` and missed-block bounds `2*n/m^3` follow
for families indexed by at most `n` words. -/
theorem exists_sparse_pivots : SparsePivots α σ := by
  intro k b W B hb hn hw hd hs
  obtain ⟨P, hP, h⟩ := exists_sparse_pivots_improved W B hb hn hw hd hs
  exact ⟨P, by omega, fun w hw i => (h w hw i).trans (by omega)⟩

end RankingsWithoutFrequencies.Foundations.Choice
