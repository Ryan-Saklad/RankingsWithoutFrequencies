module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWitnessSum
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakUnits
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Attaining the marked-word isolation and witness-sum bounds -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakJoin
open scoped Classical

/-- At the threshold, none of the marked unit words can be tested on s
coordinates. Since the whole cube has just s+1 coordinates, each of their
minimum witness sizes is exactly s+1. This attains the total witness bound
for every m, including m=s+1 where all words of weight at most two occur. -/
theorem weakPatternIsolationSharp : WeakPatternIsolationSharp := by
  intro s m pos few
  obtain ⟨Z,U,size,dis,count,same⟩ := weakHiddenUnits s m (Fintype.card_fin (s+1)) few
  let e : Finset (Fin (s+1)) ↪ (Fin (s+1) → Bool) := ⟨weakSetBit,weakSetBit_injective⟩
  refine ⟨(Z ∪ U).map e,U.map e,map_subset_map.mpr subset_union_right,by rwa [card_map],?_,?_⟩
  · rw [card_map,card_union_of_disjoint dis,size]
    have choose := Nat.two_mul_choose_two m
    have h : m - 1 + 1 = m := by omega
    have mul := congrArg (fun n => m*n) h
    nlinarith only [count,choose,mul]
  · intro x hx r
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    constructor
    · rintro ⟨R,small,sep⟩
      by_contra! narrow
      obtain ⟨z,hz,fit⟩ := (same R (by omega) (weakSetBit u)).mp
        ⟨u,mem_union_right _ hu,fun _ _ => rfl⟩
      have eq := e.injective (sep (e z) (mem_map.mpr ⟨z,mem_union_left _ hz,rfl⟩) fit)
      exact disjoint_left.mp dis hz (eq.symm ▸ hu)
    · intro large
      refine ⟨univ,by simpa using large,fun y _ fit => ?_⟩
      exact funext fun i => fit i (mem_univ _)

end RankingsWithoutFrequencies.Foundations.Choice
