module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankJoinClean

/-! # Extending an arbitrary list through a bounded projection -/

@[expose] public section

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch
open scoped Classical

namespace WeakJoin

variable {X I : Type*}

variable {w : X → I → Bool} {L Y : Finset I} {t k n : ℕ}
    {W : Set (Finset X)}

/-- An arbitrary list can be represented on the allowable population by
at most one fewer test than the number of old candidate words. The new
batch is retained in full. -/
theorem compress (w : X → I → Bool) (Y : Finset I) (prior : Finset (↥L → Bool)) :
    ∃ D : Finset I, D.card ≤ prior.card - 1 + Y.card ∧
      ∃ f : (↥D → Bool) → (↥(L ∪ Y) → Bool),
        ∀ x, code w L x ∈ prior → f (code w D x) = code w (L ∪ Y) x := by
  obtain ⟨R, size, sep⟩ := separate prior
  let D := R.image Subtype.val ∪ Y
  have bound : D.card ≤ prior.card - 1 + Y.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_image_le.trans size) _)
  have decode (a : ↥D → Bool) : ∃ u, ∀ x,
      code w L x ∈ prior → code w D x = a → u = code w (L ∪ Y) x := by
    by_cases hit : ∃ z, code w L z ∈ prior ∧ code w D z = a
    case neg => exact ⟨fun _ => false, fun x hx eq => (hit ⟨x, hx, eq⟩).elim⟩
    obtain ⟨z, hz, za⟩ := hit
    refine ⟨code w (L ∪ Y) z, fun x hx xa => ?_⟩
    have same := za.trans xa.symm
    have old := sep _ hz _ hx fun i hi =>
      congrFun same ⟨i.1, mem_union_left _ (mem_image_of_mem _ hi)⟩
    funext i
    rcases mem_union.mp i.2 with left | right
    · exact congrFun old ⟨i.1, left⟩
    · exact congrFun same ⟨i.1, mem_union_right _ right⟩
  choose f hf using decode
  exact ⟨D, bound, f, fun x hx => hf _ x hx rfl⟩

/-- Any function on profiles preserves the optional-word budget. -/
theorem Covers.image {D : Finset I} {p : Lists D} {s : Finset (↥D → Bool)}
    (h : Covers s n p) (f : (↥D → Bool) → (↥L → Bool)) :
    Covers (s.image f) n (p.1.image f, p.2.image f) := by
  refine ⟨image_mono f h.1, ?_, card_image_le.trans h.2.2⟩
  simpa only [image_union] using image_mono f h.2.1

/-- Relearn a compressed projection and lift all words, including any
optional word, back to the enlarged list. -/
theorem extend (w : X → I → Bool) : Extend w := by
  intro t k L Y prior ht cap batch size
  obtain ⟨D, len, f, lift⟩ := compress w Y prior
  have plan := short_clean w ht cap (L := D) (by omega)
  refine follow plan (fun _ ha => ha.1) (k := 0) (by decide) ?_
  intro p
  refine Solves.constant (p.1.image f, p.2.image f) ?_
  rintro A ⟨⟨_, ha⟩, hp⟩
  have eq : (profiles w D A).image f = profiles w (L ∪ Y) A := by
    unfold profiles
    rw [image_image]
    exact image_congr fun x hx => lift x (ha (mem_image_of_mem _ hx))
  rw [← eq]
  exact hp.image f

/-- The upper list stays small enough to start the next extension. -/
theorem Covers.next_size {A : Finset X} {p : Lists L}
    (h : Covers (profiles w L A) (tolerance t k) p) (size : A.card ≤ k)
    (cap : k ≤ 2*t) : (p.1 ∪ p.2).card ≤ 2*t+1 := by
  have one : tolerance t k ≤ 1 := by unfold tolerance; split <;> omega
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_le_card h.1).trans (card_image_le.trans (size.trans cap))) (h.2.2.trans one))

/-- Count certified words to resolve a last candidate. When the cap is
small enough all words are already certified. -/
noncomputable def close (k : ℕ) (p : Lists L) :=
  if p.1.card = k then p.1 else p.1 ∪ p.2

theorem Covers.close_eq {s : Finset (↥L → Bool)} {p : Lists L}
    (h : Covers s (tolerance t k) p) (exactSize : k ≤ t+1 ∨ s.card = k) :
    close k p = s := by
  unfold close
  rcases exactSize with small | size
  · have zero : p.2 = ∅ := card_eq_zero.mp (by
      have := h.2.2
      simpa [tolerance, small] using this)
    have sub := h.2.1
    rw [zero, union_empty] at sub
    simp [zero, Subset.antisymm h.1 sub]
  split
  case isTrue eq => exact eq_of_subset_of_card_le h.1 (by omega)
  case isFalse ne =>
    have le := card_le_card h.1
    have one : p.2.card ≤ 1 := h.2.2.trans (by unfold tolerance; split <;> omega)
    exact (eq_of_subset_of_card_le h.2.1 ((card_union_le _ _).trans (by omega))).symm

/-- If the enlarged list separates the individuals, its profile count
equals the known number of individuals. -/
theorem final (w : X → I → Bool) : Final w := by
  intro t k L Y prior ht cap batch size sep
  have plan := extend w t k L Y prior ht cap batch size
  refine follow plan (fun _ ha => ⟨ha.1.le, ha.2⟩) (k := 0) (by decide) ?_
  intro p
  refine Solves.constant (close k p) ?_
  rintro A ⟨⟨count, _⟩, hp⟩
  exact hp.close_eq (Or.inr ((card_image_of_injective A sep).trans count))

end WeakJoin

end RankingsWithoutFrequencies.Foundations.Choice
