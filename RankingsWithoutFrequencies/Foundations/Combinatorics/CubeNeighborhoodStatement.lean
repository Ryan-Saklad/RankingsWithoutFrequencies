module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic

/-! # Vertex neighborhoods in the Boolean cube -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Combinatorics

open Finset
open scoped symmDiff

/-- Closed one-step neighborhood when precisely the coordinates in `s`
may be flipped. Words are represented by their supports. -/
def cubeNeighborhood {I : Type*} [DecidableEq I] (s : Finset I) (M : Finset (Finset I)) :
    Finset (Finset I) :=
  M ∪ ((M ×ˢ s).image fun p => p.1 ∆ {p.2})

/-- Three vertex-isoperimetric bounds on a cube with `n` available
coordinates. The quadratic bound is exact for a nonempty family through
size `n+1`. At size `n+2` one gets the larger bound for a ball and a pair.
A family as large as the radius-two ball has a closed neighborhood at
least as large as the radius-three ball. -/
def CubeNeighborhoodBounds (I : Type*) [DecidableEq I] : Prop :=
  ∀ (s : Finset I) (M : Finset (Finset I)),
    let n := s.card
    let m := M.card
    let c := (cubeNeighborhood s M).card
    (0 < m → 2 + (2*n+1)*m ≤ 2*c+m*m) ∧
    (n+2 ≤ m → n*n+3*n ≤ 2*c+2) ∧
    (1+n+Nat.choose n 2 ≤ m → 1+n+Nat.choose n 2+Nat.choose n 3 ≤ c)

end RankingsWithoutFrequencies.Foundations.Combinatorics
