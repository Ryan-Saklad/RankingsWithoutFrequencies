module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuRoundRobinStatement
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuEdgeMass
public import RankingsWithoutFrequencies.Foundations.Probability.PushEvent

@[expose] public section

/-! # Rankings with a single favorite in each block

The alternatives are ordered in blocks. A ranking promotes its designated
favorite to the top of each block by swapping two ranks. For an arbitrary
menu, the ranks outside the highest occupied block are irrelevant. Thus
separate distributions of the block favorites determine all menu shares.
-/

noncomputable section

namespace RankingsWithoutFrequencies.Foundations.Choice.RankBlocks

open Finset RankingsWithoutFrequencies.Foundations.Probability
open scoped Classical

variable {A L : Type*} [LinearOrder A] [LinearOrder L] [OrderTop L]

/-- Exchange the rank of a designated favorite with the top rank of each block. -/
def promote (σ : A → L) : Equiv.Perm (A ×ₗ L) where
  toFun x := toLex ((ofLex x).1, Equiv.swap (σ (ofLex x).1) ⊤ (ofLex x).2)
  invFun x := toLex ((ofLex x).1, Equiv.swap (σ (ofLex x).1) ⊤ (ofLex x).2)
  left_inv x := by simp
  right_inv x := by simp

omit [LinearOrder A] in
theorem promote_apply (σ : A → L) (x : A ×ₗ L) :
    promote σ x = toLex ((ofLex x).1, Equiv.swap (σ (ofLex x).1) ⊤ (ofLex x).2) := rfl

/-- A profile of favorites indexed by a latent vertex. -/
def ranking {I : Type*} (code : A → I → L) (v : I) : Equiv.Perm (A ×ₗ L) :=
  promote fun a => code a v

/-- The highest occupied block is independent of the designated favorites. -/
theorem winner_block (S : RankMenu (A ×ₗ L)) (r s : A → L) :
    (ofLex (rankMenuChoice (promote r) S)).1 = (ofLex (rankMenuChoice (promote s) S)).1 := by
  have hr1 := rankMenuChoice_mem (promote r) S
  have hs1 := rankMenuChoice_mem (promote s) S
  apply le_antisymm
  · exact (Prod.Lex.toLex_le_toLex'.1 (rankMenuChoice_le (promote s) S hr1)).1
  · exact (Prod.Lex.toLex_le_toLex'.1 (rankMenuChoice_le (promote r) S hs1)).1

/-- For each nonempty menu, only one block's favorite affects its winner. -/
theorem winner_depends_on_one_block (S : RankMenu (A ×ₗ L)) :
    ∃ a, ∀ r s : A → L, r a = s a →
      rankMenuChoice (promote r) S = rankMenuChoice (promote s) S := by
  let t : A → L := fun _ => ⊤
  refine ⟨(ofLex (rankMenuChoice (promote t) S)).1, ?_⟩
  intro r s h
  have he (u : A → L) : promote r (rankMenuChoice (promote u) S) =
      promote s (rankMenuChoice (promote u) S) := by
    rw [promote_apply, promote_apply, winner_block S u t, h]
  have hr1 := rankMenuChoice_mem (promote r) S
  have hs1 := rankMenuChoice_mem (promote s) S
  apply (promote r).injective
  refine le_antisymm ?_ (rankMenuChoice_le (promote r) S hs1)
  rw [he, he]
  exact rankMenuChoice_le (promote s) S hr1

variable [Fintype A] [Fintype L]

/-- The menu containing one whole block. -/
def menu (a : A) : RankMenu (A ×ₗ L) :=
  ⟨univ.filter (fun x => (ofLex x).1 = a), ⟨toLex (a, ⊤), by simp⟩⟩

/-- The remaining set when deletion reaches the top of the indicated block. -/
def remaining (a : A) : Finset (A ×ₗ L) :=
  univ.filter (fun x => (ofLex x).1 ≤ a)

@[simp] theorem mem_menu (a : A) (x : A ×ₗ L) : x ∈ (menu a).1 ↔ (ofLex x).1 = a := by
  simp [menu]

omit [LinearOrder L] [OrderTop L] in
@[simp] theorem mem_remaining (a : A) (x : A ×ₗ L) :
    x ∈ remaining a ↔ (ofLex x).1 ≤ a := by
  simp [remaining]

@[simp] theorem menu_winner (σ : A → L) (a : A) :
    rankMenuChoice (promote σ) (menu a) = toLex (a, σ a) := by
  refine rankMenuChoice_eq_of_mem_max _ _ ((mem_menu _ _).2 rfl) ?_
  intro x hx
  have he := (mem_menu a x).1 hx
  change promote σ x ≤ promote σ (toLex (a, σ a))
  rw [promote_apply, promote_apply]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨he.le, fun _ => by simp⟩

theorem edge_iff (σ : A → L) (a : A) (j : L) :
    rankLowerSet (promote σ) (toLex (a, j)) = remaining a ↔ σ a = j := by
  constructor
  · intro he
    have hh : rankMenuChoice (promote σ) (menu a) = toLex (a, j) := by
      rw [rankMenuChoice_eq_iff_subset_rankLowerSet, he]
      exact ⟨(mem_menu _ _).2 rfl, fun x hx => (mem_remaining _ _).2 ((mem_menu _ _).1 hx).le⟩
    rw [menu_winner] at hh
    exact congrArg (fun x => (ofLex x).2) hh
  · rintro rfl
    ext x
    rw [mem_rankLowerSet, mem_remaining, promote_apply, promote_apply]
    exact ⟨fun hh => (Prod.Lex.toLex_le_toLex'.1 hh).1,
      fun hh => Prod.Lex.toLex_le_toLex'.2 ⟨hh, fun _ => by simp⟩⟩

variable {I J : Type*}

theorem ranking_injective {code : A → I → L}
    (hc : Function.Injective (fun v a => code a v)) : Function.Injective (ranking code) := by
  intro v w hvw
  apply hc
  funext a
  have he := congrArg (fun r => rankMenuChoice r (menu a)) hvw
  simp only [ranking, menu_winner] at he
  exact congrArg (fun x => (ofLex x).2) he

variable [Fintype I] [Fintype J]

theorem menu_mass (code : A → I → L) (p : I → ℝ) (a : A) (j : L) :
    rankMenuMass (pushMass (ranking code) p) (menu a) (toLex (a, j)) =
      pushMass (code a) p j := by
  rw [rankMenuMass, eventMass_pushMass, ← eventMass_fiber]
  congr 1
  ext v
  simp [ranking]

theorem edge_mass (code : A → I → L) (p : I → ℝ) (a : A) (j : L) :
    rankEdgeMass (pushMass (ranking code) p) (toLex (a, j)) (remaining a) =
      pushMass (code a) p j := by
  rw [rankEdgeMass, eventMass_pushMass, ← eventMass_fiber]
  congr 1
  ext v
  simp [ranking, edge_iff]

/-- Agreement of each block favorite's law implies agreement of all menu shares. -/
theorem menu_mass_eq (c : A → I → L) (d : A → J → L) (p : I → ℝ) (q : J → ℝ)
    (h : ∀ a, pushMass (c a) p = pushMass (d a) q) (S : RankMenu (A ×ₗ L)) (i : A ×ₗ L) :
    rankMenuMass (pushMass (ranking c) p) S i = rankMenuMass (pushMass (ranking d) q) S i := by
  obtain ⟨a, ha⟩ := winner_depends_on_one_block S
  let f (j : L) := rankMenuChoice (promote (fun _ : A => j)) S
  have hc : (fun r => rankMenuChoice r S) ∘ ranking c = f ∘ c a := by
    funext v
    exact ha (fun b => c b v) (fun _ => c a v) rfl
  have hd : (fun r => rankMenuChoice r S) ∘ ranking d = f ∘ d a := by
    funext v
    exact ha (fun b => d b v) (fun _ => d a v) rfl
  rw [rankMenuMass, rankMenuMass, eventMass_fiber, eventMass_fiber,
    pushMass_comp, pushMass_comp, hc, hd, ← pushMass_comp, ← pushMass_comp, h]

end RankingsWithoutFrequencies.Foundations.Choice.RankBlocks
