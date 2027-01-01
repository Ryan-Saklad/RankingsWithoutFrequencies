module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCubeProfileStatement

/-! # Nine private words at width four -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- At width four the twelve lines of a nine-point plane hide all nine
unit vectors. Every five points contain a line. In dimension five the
minimum overlap for nine private words is thirteen. -/
def WeakNinePointGap : Prop :=
  (∃ L : Finset (Finset (Fin 9)), L.card = 12 ∧
    (∀ l ∈ L, l.card = 3) ∧
    (∀ p : Fin 9, (L.filter fun l => p ∈ l).card = 4) ∧
    (∀ p q : Fin 9, p ≠ q → (L.filter fun l => p ∈ l ∧ q ∈ l).card = 1) ∧
    (∀ S : Finset (Fin 9), 5 ≤ S.card → ∃ l ∈ L, l ⊆ S) ∧
    SameWeakPatterns weakSetBit 4 (L ∪ univ.image fun i => ({i} : Finset (Fin 9))) L) ∧
  IsLeast (weakCubeOverlaps (Fin 5) 4 9) 13

/-- For any ten or more names one can divide nine private rankings in
any prescribed sizes with twelve common rankings, fewer than any pair
of indistinguishable populations on five bits at width four. -/
def GreedyRankWeakNine (V : Type*) [Fintype V] [LinearOrder V] : Prop :=
  10 ≤ Fintype.card V → ∀ a b : ℕ, a+b = 9 →
    ∃ A B : Finset (Equiv.Perm V), SameRankPatterns 4 A B ∧
      (A \ B).card = a ∧ (B \ A).card = b ∧ (A ∩ B).card = 12 ∧
      ∀ c ∈ weakCubeOverlaps (Fin 5) 4 9, (A ∩ B).card < c

end RankingsWithoutFrequencies.Foundations.Choice
