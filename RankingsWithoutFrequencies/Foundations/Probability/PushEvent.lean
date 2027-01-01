module

public import RankingsWithoutFrequencies.Foundations.Probability.Coupling

/-! # Event mass of a pushed-forward law

The mass that `pushMass f p` gives an event `S` is the mass that `p` gives its
preimage `f ⁻¹' S` (`eventMass_pushMass`). This is the finite change of variables
for events; `pushMass_integral` is the same identity for an arbitrary test function.
-/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Probability

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

/-- The event mass of a pushforward is the event mass of the preimage. -/
theorem eventMass_pushMass (f : X → A) (p : X → ℝ) (S : Set A) :
    eventMass (pushMass f p) S = eventMass p (f ⁻¹' S) := by
  classical
  simpa only [eventMass_def, Set.mem_preimage, mul_ite, mul_one, mul_zero] using
    pushMass_integral f p (fun a => if a ∈ S then (1 : ℝ) else 0)

omit [Fintype A] in
/-- The event `{x | f x = a}` has the mass of the atom `a` of the pushforward. -/
theorem eventMass_fiber (f : X → A) (p : X → ℝ) (a : A) :
    eventMass p {x | f x = a} = pushMass f p a := by
  rw [eventMass_def, pushMass]
  rfl

end RankingsWithoutFrequencies.Foundations.Probability
