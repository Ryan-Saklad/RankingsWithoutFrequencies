module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOrderBounds

/-! # Optimal query counts in the four population regimes -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch WeakJoin

variable {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}

private theorem optimum (W : Set (Finset (Equiv.Perm V)))
    (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k)
    (family : Admissible t k ∧ W ⊆ rankPopulations V t k)
    (lower : ∀ q : ℕ, Solves rankComparisonBit W (fun A out => out = A) t q →
      recoveryLogScale (Fintype.card V) k ≤ 20*(q : ℝ)) :
    ∃ q : ℕ, IsLeast {b | Solves rankComparisonBit W (fun A out => out = A) t b} q ∧
      QueryRegimes (Fintype.card V) k q := by
  let n := Fintype.card V
  let Q := {b | Solves rankComparisonBit W (fun A out => out = A) t b}
  obtain ⟨ad,sub⟩ := family
  obtain ⟨b,plan,_,cost⟩ := greedyRankWideRoundCost (V := V) t k (by omega) hk ad
  have mem : b ∈ Q := plan.subset sub
  have least : IsLeast Q (sInf Q) :=
    ⟨Nat.sInf_mem ⟨_,mem⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨_,least,queryRegimes_of_bounds hn hk (lower _ least.1)
    ((Nat.cast_le.mpr (least.2 mem)).trans cost) ?_⟩
  have pairs : roundCost t k * (n.choose 2 ⌈/⌉ t) ∈ Q :=
    (all_pairs_strategy ad).subset sub
  have rounds : n.choose 2 ⌈/⌉ t ≤ n*n ⌈/⌉ k := by
    rw [ceilDiv_le_iff_le_mul ad.1,Nat.choose_two_right]
    have h := ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans
      ((ceilDiv_le_iff_le_mul hk).mp (le_refl (n*n ⌈/⌉ k)))).trans
        (Nat.mul_le_mul_right _ ad.2.1)
    rw [Nat.mul_assoc] at h
    omega
  exact (least.2 pairs).trans (Nat.mul_le_mul (min_le_left _ _) rounds)

/-- In the uniform width range through `k`, the least attainable query
budget has explicit sorting, linear, inverse-size and constant bounds. -/
theorem greedyRankWeakQueryRegimes : GreedyRankWeakQueryRegimes V := by
  intro k t hn hk ht best
  constructor
  · intro proper wide
    exact optimum _ hn hk (known_rank_family V hk wide) fun q plan =>
      (greedyRankCostLower (V := V) k t q hn hk ht (.inl ⟨proper,plan⟩)).1
  · intro wide
    exact optimum _ hn hk (cap_rank_family V hk wide) fun q plan =>
      (greedyRankCostLower (V := V) k t q hn hk ht (.inr plan)).1

end RankingsWithoutFrequencies.Foundations.Choice
