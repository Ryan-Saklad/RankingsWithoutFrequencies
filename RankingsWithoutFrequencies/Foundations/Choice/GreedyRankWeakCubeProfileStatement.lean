module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCubeStatement

/-! # Comparing overlap on a cube and in rankings -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open scoped symmDiff

/-- Possible sizes of the common population of two sets of binary words
on `I` with `m` private words and equal reports through width `t`. -/
def weakCubeOverlaps (I : Type*) [DecidableEq I] (t m : ℕ) : Set ℕ :=
  {j | ∃ A B : Finset (Finset I), SameWeakPatterns weakSetBit t A B ∧
    (A ∆ B).card = m ∧ (A ∩ B).card = j}

/-- Minimum overlap on the cube of dimension `t+1` through `t+3`
private words, and the cubic lower bound at `t²` private words. -/
def WeakCubeProfile (I : Type*) [DecidableEq I] [Fintype I] : Prop :=
  ∀ t : ℕ, Fintype.card I = t+1 →
    (∀ m : ℕ, 1 ≤ m → m ≤ t+2 →
      ∃ c : ℕ, IsLeast (weakCubeOverlaps I t m) c ∧ 2*c+m*(m+1) = 2*(m*(t+1)+1)) ∧
    (2 ≤ t → IsLeast (weakCubeOverlaps I t (t+3)) ((t+1).choose 2 + t-2)) ∧
    (4 ≤ t → (weakCubeOverlaps I t (t*t)).Nonempty ∧
      ∀ c ∈ weakCubeOverlaps I t (t*t), (t+1)*(t*t+12) ≤ 6*c+4*t*(t+1))

/-- With `t+3` private words, rankings need strictly fewer common words
than the dimension-`t+1` cube for `t≥4`. At `t²` private words and `t≥15`,
the same separation holds for any prescribed split of the private rankings. -/
def GreedyRankWeakCubeComparison (I V : Type*) [DecidableEq I] [Fintype I] [Fintype V]
    [LinearOrder V] : Prop :=
  ∀ t : ℕ, Fintype.card I = t+1 →
    (4 ≤ t → t+3 ≤ Fintype.card V →
      ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧ (A ∆ B).card = t+3 ∧
        ∀ c ∈ weakCubeOverlaps I t (t+3), (A ∩ B).card < c) ∧
    (15 ≤ t → t*t+2*t ≤ Fintype.card V → ∀ a b : ℕ, a+b = t*t →
      ∃ A B : Finset (Equiv.Perm V), SameRankPatterns t A B ∧
        (A \ B).card = a ∧ (B \ A).card = b ∧
        ∀ c ∈ weakCubeOverlaps I t (t*t), (A ∩ B).card < c)

end RankingsWithoutFrequencies.Foundations.Choice
