module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakCubeProfile
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOverlapThreeExact
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakQuadratic

/-! # Two strict gaps between arbitrary rankings and the smallest cube -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open scoped symmDiff

/-- The cube loses to ranking examples at `t+3` private words for `t≥4`,
and at `t²` for `t≥15` with any prescribed split on the ranking side. -/
theorem greedyRankWeakCubeComparison {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V]
    [LinearOrder V] : GreedyRankWeakCubeComparison I V := by
  intro t n
  constructor
  · intro ht room
    obtain ⟨A,B,h,ha,hb,hc⟩ := (greedyRankWeakOverlapThree t (by omega) room).2
    refine ⟨A,B,h,by rw [SameWeakPatterns.private_card,ha,hb],?_⟩
    intro c hcc
    have low := (weakCubeOverlaps.extra n (by omega)).2 hcc
    rw [Nat.ceilDiv_eq_add_pred_div] at hc
    omega
  · intro ht room a b hab
    obtain ⟨A,B,h,ha,hb,hc⟩ := weakRankPlaneSplit (by omega) room hab.le
    refine ⟨A,B,h,ha,hb,?_⟩
    intro c hcc
    have low := weakCubeOverlaps.cubic n (by omega) hcc
    nlinarith only [low, hc, Nat.mul_le_mul_left (t*t) ht]

end RankingsWithoutFrequencies.Foundations.Choice
