module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankTaggedStatement
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMass
public import RankingsWithoutFrequencies.Foundations.Choice.RankScoreOrder
public import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic

@[expose] public section

/-! # Placing each auxiliary label just below its menu winner -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset RankFlag RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

namespace RankTag

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Sorting by distinct keys realizes their order by a permutation. -/
theorem exists_reranking {W : Type*} [LinearOrder W] (f : V → W)
    (hf : Function.Injective f) :
    ∃ P : Equiv.Perm V, ∀ i j, P i ≤ P j ↔ f i ≤ f j :=
  exists_rank_of_injective_keys f hf

/-- Complete lower sets determine a ranking. -/
theorem unique {P Q : Equiv.Perm V} (eq : ∀ i, rankLowerSet P i = rankLowerSet Q i) :
    P = Q :=
  rank_eq_of_comparisons P Q fun i j => by rw [← mem_rankLowerSet,← mem_rankLowerSet,eq]

/-- The original label and auxiliary label of each item are assigned
opposite Boolean coordinates. Their roles can be exchanged independently. -/
def item (b : V → Bool) (i : V) : Label V := toLex (i,b i)

def tag (b : V → Bool) (i : V) : Label V := toLex (i,!(b i))

omit [Fintype V] [LinearOrder V] in
theorem labels (b : V → Bool) (z : Label V) : ∃ i, z = item b i ∨ z = tag b i := by
  obtain ⟨⟨i,c⟩,rfl⟩ := toLex.surjective z
  exact ⟨i,by cases h : b i <;> cases c <;> simp [item,tag,h]⟩

omit [Fintype V] [LinearOrder V] in
theorem item_inj (b : V → Bool) : Function.Injective (item b) := by
  intro i j h
  exact congrArg Prod.fst (toLex.injective h)

omit [Fintype V] [LinearOrder V] in
theorem item_ne_tag (b : V → Bool) (i j : V) : item b i ≠ tag b j := by
  by_cases h : i = j
  · subst j
    cases eq : b i <;> simp [item,tag,eq]
  simp [item,tag,h]

variable (b : V → Bool) (M : V → RankMenu V)

/-- Keys place tags immediately before their menu winner, breaking ties
among the tags by their original item order. -/
def key (P : Equiv.Perm V) (z : Label V) : V ×ₗ (Bool ×ₗ V) :=
  let i := (ofLex z).1
  if (ofLex z).2 = b i then toLex (P i,toLex (true,i))
  else toLex (P (rankMenuChoice P (M i)),toLex (false,i))

omit [Fintype V] in
@[simp] theorem key_item (P : Equiv.Perm V) (i : V) :
    key b M P (item b i) = toLex (P i,toLex (true,i)) := by simp [key,item]

omit [Fintype V] in
@[simp] theorem key_tag (P : Equiv.Perm V) (i : V) :
    key b M P (tag b i) = toLex (P (rankMenuChoice P (M i)),toLex (false,i)) := by
  cases h : b i <;> simp [key,tag,h]

omit [Fintype V] in
theorem key_inj (P : Equiv.Perm V) : Function.Injective (key b M P) := by
  intro x y
  obtain ⟨i,h|h⟩ := labels b x <;> obtain ⟨j,k|k⟩ := labels b y <;>
    rw [h,k] <;> simp <;> grind

noncomputable def lift (P : Equiv.Perm V) : Equiv.Perm (Label V) :=
  (exists_reranking _ (key_inj b M P)).choose

theorem lower (P : Equiv.Perm V) (z y : Label V) :
    y ∈ rankLowerSet (lift b M P) z ↔ key b M P y ≤ key b M P z := by
  rw [mem_rankLowerSet]
  exact (exists_reranking _ (key_inj b M P)).choose_spec y z

theorem item_item (P : Equiv.Perm V) (x i : V) :
    item b i ∈ rankLowerSet (lift b M P) (item b x) ↔ i ∈ rankLowerSet P x := by
  rw [lower,key_item,key_item,Prod.Lex.toLex_le_toLex',mem_rankLowerSet]
  exact ⟨And.left,fun h => ⟨h,fun eq => by rw [P.injective eq]⟩⟩

theorem win_le (P : Equiv.Perm V) (S : RankMenu V) (x : V) :
    P (rankMenuChoice P S) ≤ P x ↔ S.val ⊆ rankLowerSet P x := by
  refine ⟨fun le y hy => (mem_rankLowerSet P x y).mpr ((rankMenuChoice_le P S hy).trans le),?_⟩
  exact fun sub => (mem_rankLowerSet P x _).mp (sub (rankMenuChoice_mem P S))

theorem tag_item (P : Equiv.Perm V) (x i : V) :
    tag b i ∈ rankLowerSet (lift b M P) (item b x) ↔ (M i).val ⊆ rankLowerSet P x := by
  rw [lower,key_item,key_tag,Prod.Lex.toLex_le_toLex',← win_le]
  exact ⟨And.left,fun h => ⟨h,fun _ => Prod.Lex.toLex_le_toLex.mpr (Or.inl (show false < true by decide))⟩⟩

theorem item_tag (P : Equiv.Perm V) (i x : V) :
    item b x ∈ rankLowerSet (lift b M P) (tag b i) ↔ P x < P (rankMenuChoice P (M i)) := by
  rw [lower]
  simp [Prod.Lex.toLex_le_toLex]

theorem tag_tag (P : Equiv.Perm V) (i j : V) :
    tag b j ∈ rankLowerSet (lift b M P) (tag b i) ↔
      (M j).val ⊆ rankLowerSet P (rankMenuChoice P (M i)) ∧
        (rankMenuChoice P (M i) ∈ (M j).val → j ≤ i) := by
  rw [lower,key_tag,key_tag,Prod.Lex.toLex_le_toLex',← win_le]
  constructor
  · rintro ⟨le,tie⟩
    exact ⟨le,fun h => by
      simpa [Prod.Lex.toLex_le_toLex] using tie (le_antisymm le (rankMenuChoice_le P _ h))⟩
  rintro ⟨le,tie⟩
  refine ⟨le,fun eq => ?_⟩
  have same := P.injective eq
  have mem : rankMenuChoice P (M i) ∈ (M j).val := same ▸ rankMenuChoice_mem P (M j)
  simpa [Prod.Lex.toLex_le_toLex] using tie mem

end RankTag

end RankingsWithoutFrequencies.Foundations.Choice
