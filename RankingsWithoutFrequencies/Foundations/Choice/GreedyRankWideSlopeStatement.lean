module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSlopeStatement
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # A single counting family at all comparison widths -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch RankingsWithoutFrequencies.Foundations.Sequence

variable (V : Type*) [Fintype V] [LinearOrder V]

/-- For s positive and any admissible grid, one family of (b!)^(ps)
populations of size k simultaneously satisfies the bit bound and the
win-count bound at every query depth and width. Only paths on the
family need to obey these bounds, and the tree may make errors. -/
def GreedyRankWideSlopeFamily : Prop :=
  let n := Fintype.card V
  ∀ p b s k : ℕ, 1 ≤ s → RankSlopeRoom n p b s k →
    ∃ H : Finset (Finset (Equiv.Perm V)),
      H.card = (Nat.factorial b)^(p*s) ∧ (∀ A ∈ H, A.card = k) ∧
      ∀ (t q : ℕ) (T : QueryTree (Finset (V × V)) (Set (V × V → Bool))
          (Finset (Equiv.Perm V))),
        (∀ A ∈ H, T.depth (reply rankComparisonBit A) ≤ q ∧
          ∀ S ∈ T.queries (reply rankComparisonBit A), S.card ≤ t) →
        let c := (H.filter fun A => T.run (reply rankComparisonBit A) = A).card
        c ≤ 2^(q*t) ∧ (c : ℝ) ≤ (1+(t : ℝ)/(s*n))^(2*(s*n)*q)

/-- A deterministic strategy which recovers every population of size k
must have enough transcripts to distinguish the independent permutations
of every admissible slope grid. -/
def GreedyRankWideSlope : Prop :=
  let n := Fintype.card V
  ∀ p b s k t q : ℕ, 1 ≤ s → RankSlopeRoom n p b s k →
    ∀ W : Set (Finset (Equiv.Perm V)), (∀ A, A.card = k → A ∈ W) →
      Solves rankComparisonBit W (fun A out => out = A) t q →
        (Nat.factorial b : ℝ)^(p*s) ≤ (1+(t : ℝ)/(s*n))^(2*(s*n)*q)

end RankingsWithoutFrequencies.Foundations.Choice
