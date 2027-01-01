module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideUpper
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWideLower

@[expose] public section

/-! # Matching bounds for the least successful deterministic query budget -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch WeakJoin
open scoped Classical

/-- Once a strategy exists, the least successful natural budget is
attained. It inherits every universal lower bound and any exhibited
upper bound. -/
theorem WeakBatch.least_budget {X I O : Type*} {w : X → I → Bool}
    {W : Set (Finset X)} {good : Finset X → O → Prop} {t : ℕ} {a b c : ℝ}
    (upper : ∃ q : ℕ, Solves w W good t q ∧ (q : ℝ) ≤ b)
    (lower : ∀ q : ℕ, Solves w W good t q → a ≤ c * (q : ℝ)) :
    ∃ q : ℕ, IsLeast {q | Solves w W good t q} q ∧ a ≤ c * (q : ℝ) ∧ (q : ℝ) ≤ b := by
  obtain ⟨u,plan,cost⟩ := upper
  have live : ∃ q, Solves w W good t q := ⟨u,plan⟩
  have least : IsLeast {q | Solves w W good t q} (Nat.find live) :=
    ⟨Nat.find_spec live,fun _ h => Nat.find_min' live h⟩
  exact ⟨_,least,lower _ least.1,(Nat.cast_le.mpr (least.2 plan)).trans cost⟩

variable {V : Type*} [Fintype V] [LinearOrder V] {C : ℝ}

/-- A single upper coefficient works for both exact and capped
populations. The lower bound and upper bound apply to the same least
budget over adaptive decision trees. -/
theorem greedyRankWide (hc : 0 < C) (sort : ParallelSort V C) :
    GreedyRankWide V C := by
  intro k t hn hk
  obtain ⟨known,cap⟩ := greedyRankWideThresholdLower (V := V) k hn hk
  have upper := greedyRankWideUpper hc sort k t (by omega) hk
  constructor
  · intro room legal
    obtain ⟨width,sub⟩ := known_rank_family V hk legal
    obtain ⟨q,plan,cost⟩ := upper width
    exact least_budget ⟨q,plan.subset sub,cost⟩ (fun m => known room t m legal)
  · intro legal
    obtain ⟨width,sub⟩ := cap_rank_family V hk legal
    obtain ⟨q,plan,cost⟩ := upper width
    exact least_budget ⟨q,plan.subset sub,cost⟩ (fun m => cap t m legal)

end RankingsWithoutFrequencies.Foundations.Choice
