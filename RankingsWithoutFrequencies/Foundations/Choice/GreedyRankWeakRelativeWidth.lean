module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakOrdersStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakWidthScale

/-! # Least width for a prescribed fractional loss -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open WeakBatch

/-- Explicit size and width constants, uniform across ordered name sets. -/
theorem greedyRankWeakRelativeWidth {V : Type*} [Fintype V] [LinearOrder V] :
    GreedyRankWeakRelativeWidth V := by
  intro ε hp he k large room
  obtain ⟨hk,hε⟩ := max_le_iff.mp large
  have sqrt : 1 / (2*ε) ≤ Real.sqrt k :=
    Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hε))
  have hsmall : Real.sqrt k / 2 ≤ ε*k := by
    have mul := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (show 0 < 2*ε by positivity)).mp sqrt) (Real.sqrt_nonneg k)
    nlinarith only [mul, congrArg (fun x => ε*x) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k))]
  let W := {t | ∃ q d : ℕ, (d : ℝ) < ε*k ∧
      Solves (rankComparisonBit (V := V)) {A | A.card = k}
        (fun A (E : Finset (Equiv.Perm V)) => E.card = k ∧ (A \ E).card ≤ d) t q}
  obtain ⟨⟨d,_,hd,plan⟩,low⟩ := greedyRankWeakWidthScale (V := V) k (by omega)
  have top : ⌈2*Real.sqrt k⌉₊ ∈ W := ⟨_,d,hd.trans_le hsmall,plan⟩
  have mem := Nat.sInf_mem (s := W) ⟨_,top⟩
  refine ⟨sInf W,⟨mem,fun _ h => Nat.sInf_le h⟩,?_,Nat.sInf_le top⟩
  by_contra! bad
  obtain ⟨q,r,hr,solve⟩ := mem
  have bound : (k : ℝ) ≤ 10*(r : ℝ) := by exact_mod_cast low hk room _ q r bad solve
  linarith only [bound,hr,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k)]

end RankingsWithoutFrequencies.Foundations.Choice
