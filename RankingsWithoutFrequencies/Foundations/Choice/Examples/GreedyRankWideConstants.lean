module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideCost

@[expose] public section

/-! # Ten rankings on one thousand names -/

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open WeakJoin WeakBatch

/-- The explicit simulation uses 55 weak queries per extension,
16,484 extensions, and at most 906,620 width-five queries overall.
The last arithmetic comparison evaluates the upper-bound formula of
Mao and Wu, Annals of Statistics 2022, Theorem 2.7, for width eleven. -/
theorem greedyRankWideConstants {V : Type*} [Fintype V] [LinearOrder V]
    (size : Fintype.card V = 1000) :
    roundCost 5 10 = 55 ∧ mergeRounds 1000 5 = 16484 ∧
    Solves (rankComparisonBit (V := V)) {A | A.card = 10} (fun A out => out = A) 5 906620 ∧
    10 + 1 = (11 : ℕ) ∧ 1 + 10 * (1000-1) * (1000-2) / 2 = (4985011 : ℕ) := by
  have width : knownWidth 10 ≤ 5 := by decide
  obtain ⟨ok,sub⟩ := known_rank_family V (by decide : 1 ≤ 10) width
  have plan := (greedyRankWideBeta V 5 10 ok).subset sub
  rw [size] at plan
  have a : roundCost 5 10 = 55 := by decide
  have b : mergeRounds 1000 5 = 16484 := by
    have levels : Nat.clog 2 (1000 ⌈/⌉ 5) = 8 := by
      have low := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
        (by decide : 2^7 < (1000 ⌈/⌉ 5 : ℕ))
      exact le_antisymm (Nat.clog_le_of_le_pow (by decide)) low
    rw [mergeRounds,Nat.choose_two_right,levels]
    decide
  rw [a,b] at plan
  exact ⟨a,b,plan,by decide,by decide⟩

end RankingsWithoutFrequencies.Foundations.Choice.Examples
