module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankBatchStatement
public import RankingsWithoutFrequencies.Foundations.Probability.UniformPMF
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Basic

/-! # Weak and equal-weight replies for five rankings of four names -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice.Examples

open WeakBatch RankingsWithoutFrequencies.Foundations.Probability

namespace FourNames

/-- Names a, b, c, d are 0, 1, 2, 3. Larger rank values win. -/
def abcd : Equiv.Perm (Fin 4) := Fin.revPerm

def bacd : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans abcd

def acbd : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans abcd

def abdc : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans abcd

def badc : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans abdc

def adbc : Equiv.Perm (Fin 4) := (Equiv.swap 1 3).trans abdc

/-- The four shared rankings. -/
def common : Finset (Equiv.Perm (Fin 4)) := {bacd, acbd, badc, adbc}

def left : Finset (Equiv.Perm (Fin 4)) := insert abcd common

def right : Finset (Equiv.Perm (Fin 4)) := insert abdc common

/-- The consecutive comparisons accepting the order abcd. -/
def chain : Finset (Fin 4 × Fin 4) := {(1,0),(2,1),(3,2)}

/-- The outcome in which a beats b and c beats d. -/
def wins : Set (Equiv.Perm (Fin 4)) :=
  {r | rankComparisonBit r (1,0) = true ∧ rankComparisonBit r (3,2) = true}

end FourNames

open FourNames

/-- Five equally likely rankings on each side have identical sets of
answers to every pair of comparisons. The event that a beats b and c
beats d has probabilities 2/5 and 1/5, and three consecutive comparisons
distinguish the supports. -/
def GreedyRankWeakFour : Prop :=
  left.card = 5 ∧ right.card = 5 ∧ (left ∩ right).card = 4 ∧
  SameRankPatterns 2 left right ∧ chain.card = 3 ∧
  (fun _ => true) ∈ reply rankComparisonBit left chain ∧
  (fun _ => true) ∉ reply rankComparisonBit right chain ∧
  ∃ (hl : left.Nonempty) (hr : right.Nonempty),
    (uniformPMFOfFinset left hl).toOuterMeasure wins = 2/5 ∧
    (uniformPMFOfFinset right hr).toOuterMeasure wins = 1/5 ∧
    (uniformPMFOfFinset left hl).toOuterMeasure wins ≠
      (uniformPMFOfFinset right hr).toOuterMeasure wins

end RankingsWithoutFrequencies.Foundations.Choice.Examples
