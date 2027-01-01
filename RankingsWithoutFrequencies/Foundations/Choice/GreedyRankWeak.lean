module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankWeakStatement
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbes
import Mathlib.Tactic

@[expose] public section

/-! # Distinguishing supports by binary patterns

The weak comparison problem is that of Mao and Wu, *Learning Mixtures of
Permutations*, <https://arxiv.org/pdf/2009.06784>, Definition 2.2 and Theorem 2.7.
An unshared word requires more rivals than the available tests. Splitting
on a test separating two unshared words forces this obstruction twice.
-/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

variable {X I : Type*} {w : X → I → Bool} {t : ℕ} {A B : Finset X}

namespace SameWeakPatterns

theorem symm (h : SameWeakPatterns w t A B) : SameWeakPatterns w t B A :=
  fun S hS f => (h S hS f).symm

/-- Fixing one answer consumes at most one of the available tests. -/
theorem cell (h : SameWeakPatterns w (t+1) A B) (i : I) (b : Bool) :
    SameWeakPatterns w t (A.filter fun x => w x i = b) (B.filter fun x => w x i = b) := by
  classical
  intro S hS f
  have big := h (insert i S) ((card_insert_le i S).trans (Nat.add_le_add_right hS 1))
  constructor
  · rintro ⟨x, hx, xf⟩
    obtain ⟨xa, xi⟩ := mem_filter.mp hx
    obtain ⟨y, yb, yx⟩ := (big (w x)).mp ⟨x, xa, fun _ _ => rfl⟩
    exact ⟨y, mem_filter.mpr ⟨yb, (yx i (mem_insert_self _ _)).trans xi⟩,
      fun j hj => (yx j (mem_insert_of_mem hj)).trans (xf j hj)⟩
  · rintro ⟨y, hy, yf⟩
    obtain ⟨yb, yi⟩ := mem_filter.mp hy
    obtain ⟨x, xa, xy⟩ := (big (w y)).mpr ⟨y, yb, fun _ _ => rfl⟩
    exact ⟨x, mem_filter.mpr ⟨xa, (xy i (mem_insert_self _ _)).trans yi⟩,
      fun j hj => (xy j (mem_insert_of_mem hj)).trans (yf j hj)⟩

/-- If one point is missing, choosing a test against each rival would isolate
it unless there are more rivals than tests allowed in a report. -/
theorem card_gt_of_missing (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    {x : X} (xa : x ∈ A) (xb : x ∉ B) : t < B.card := by
  classical
  have find (y : B) : ∃ i, w y i ≠ w x i := by
    by_contra! eq
    exact xb (sep (funext eq) ▸ y.property)
  choose g hg using find
  let S := B.attach.image g
  have size : S.card ≤ B.card := by simpa [S] using (card_image_le (s := B.attach) (f := g))
  by_contra! small
  obtain ⟨y, hy, same⟩ := (h S (size.trans small) (w x)).mp ⟨x, xa, fun _ _ => rfl⟩
  exact hg ⟨y, hy⟩ (same _ (mem_image.mpr ⟨⟨y, hy⟩, mem_attach _ _, rfl⟩))

/-- Even without equal sizes, both different supports have more than t members. -/
theorem card_gt (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ne : A ≠ B) : t < A.card := by
  by_cases sub : B ⊆ A
  · obtain ⟨x, xa, xb⟩ := not_subset.mp (fun h' : A ⊆ B => ne (Subset.antisymm h' sub))
    exact (h.card_gt_of_missing sep xa xb).trans_le (card_le_card sub)
  · obtain ⟨y, yb, ya⟩ := not_subset.mp sub
    exact h.symm.card_gt_of_missing sep yb ya

private theorem split (h : SameWeakPatterns w (t+1) A B) (sep : Function.Injective w)
    (left : ¬ A ⊆ B) (right : ¬ B ⊆ A) :
    ∃ i, ∀ b : Bool, (A.filter fun x => w x i = b) ≠ (B.filter fun x => w x i = b) ∧
      t < (A.filter fun x => w x i = b).card ∧ t < (B.filter fun x => w x i = b).card := by
  obtain ⟨x, xa, xb⟩ := not_subset.mp left
  obtain ⟨y, yb, ya⟩ := not_subset.mp right
  have diff : ∃ i, w x i ≠ w y i := by
    by_contra! eq
    exact xb ((sep (funext eq)).symm ▸ yb)
  obtain ⟨i, hi⟩ := diff
  have binary : ∀ u v : Bool, u ≠ v → ∀ b, u = b ∨ v = b := by decide
  refine ⟨i, fun b => ?_⟩
  have ne : (A.filter fun z => w z i = b) ≠ (B.filter fun z => w z i = b) := by
    intro equal
    rcases binary _ _ hi b with xbit | ybit
    · exact xb (mem_filter.mp (equal ▸ (mem_filter.mpr ⟨xa, xbit⟩))).1
    · exact ya (mem_filter.mp (equal.symm ▸ (mem_filter.mpr ⟨yb, ybit⟩))).1
  exact ⟨ne, (h.cell i b).card_gt sep ne, (h.cell i b).symm.card_gt sep ne.symm⟩

private theorem count (w : X → I → Bool) (A : Finset X) (i : I) :
    (A.filter fun x => w x i = true).card + (A.filter fun x => w x i = false).card =
      A.card := by
  simpa using card_filter_add_card_filter_not (s := A) (fun x => w x i = true)

/-- Incomparable supports have at least 2t words each, even with unequal sizes. -/
theorem two_mul_le (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (left : ¬ A ⊆ B) (right : ¬ B ⊆ A) : 2*t ≤ A.card := by
  cases t with
  | zero => simp
  | succ s =>
    obtain ⟨i, bounds⟩ := h.split sep left right
    have h₀ := (bounds false).2.1
    have h₁ := (bounds true).2.1
    have hn := count w A i
    omega

/-- With no word in common, indistinguishability requires exponentially many
words on each side. The two supports can have different cardinalities. -/
theorem pow_le_of_disjoint (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (dis : Disjoint A B) (ne : A ≠ B) : 2^t ≤ A.card := by
  induction t generalizing A B with
  | zero => simpa using (Nat.succ_le_of_lt (h.card_gt sep ne))
  | succ t ih =>
    have left : ¬ A ⊆ B := by
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (h.card_gt sep ne))
      exact fun sub => disjoint_left.mp dis hx (sub hx)
    have right : ¬ B ⊆ A := by
      obtain ⟨y, hy⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (h.symm.card_gt sep ne.symm))
      exact fun sub => disjoint_left.mp dis (sub hy) hy
    obtain ⟨i, bounds⟩ := h.split sep left right
    have half (b : Bool) : 2^t ≤ (A.filter fun x => w x i = b).card :=
      ih (h.cell i b) (dis.mono (filter_subset _ _) (filter_subset _ _)) (bounds b).1
    rw [pow_succ, mul_two, ← count w A i]
    exact Nat.add_le_add (half true) (half false)

/-- If A contains an unshared word, then either B is properly contained in A,
or incomparability supplies the stronger lower bound on A. -/
theorem add_two_le (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 2 ≤ t) (left : ¬ A ⊆ B) : t + 2 ≤ A.card := by
  by_cases right : B ⊆ A
  · have gt := h.symm.card_gt sep (fun eq => left eq.ge)
    have lt := card_lt_card (show B ⊂ A from ⟨right, left⟩)
    omega
  · have := h.two_mul_le sep left right
    omega

private theorem not_subset_cell {x : X} (xa : x ∈ A) (xb : x ∉ B)
    {i : I} {b : Bool} (hit : w x i = b) :
    ¬ A.filter (fun z => w z i = b) ⊆ B.filter (fun z => w z i = b) :=
  fun sub => xb (mem_filter.mp (sub (mem_filter.mpr ⟨xa, hit⟩))).1

/-- Incomparable supports each need at least 2t+1 words at order t ≥ 3,
even if their sizes are different. -/
theorem two_mul_add_one_le (h : SameWeakPatterns w t A B) (sep : Function.Injective w)
    (ht : 3 ≤ t) (left : ¬ A ⊆ B) (right : ¬ B ⊆ A) : 2*t + 1 ≤ A.card := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨i, bounds⟩ := h.split sep left right
    obtain ⟨x, xa, xb⟩ := not_subset.mp left
    have big := (h.cell i (w x i)).add_two_le sep (by omega) (not_subset_cell xa xb rfl)
    have lo := (bounds false).2.1
    have hi := (bounds true).2.1
    have total := count w A i
    cases val : w x i <;> rw [val] at big <;> omega

/-- A coordinate separating two unshared words of A gives an unshared
word of A in both answer cells. -/
theorem split_two [DecidableEq X] (sep : Function.Injective w) (many : 1 < (A \ B).card) :
    ∃ i, ∀ b : Bool,
      ¬ A.filter (fun x => w x i = b) ⊆ B.filter (fun x => w x i = b) := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp many
  obtain ⟨xa, xb⟩ := mem_sdiff.mp hx
  obtain ⟨ya, yb⟩ := mem_sdiff.mp hy
  have diff : ∃ i, w x i ≠ w y i := by
    by_contra! agree
    exact ne (sep (funext agree))
  obtain ⟨i, hi⟩ := diff
  have binary : ∀ u v : Bool, u ≠ v → ∀ b, u = b ∨ v = b := by decide
  refine ⟨i, fun b => ?_⟩
  rcases binary _ _ hi b with eq | eq
  · exact not_subset_cell xa xb eq
  · exact not_subset_cell ya yb eq

/-- If two unshared words lie on the first side and at least one on the second,
the first side has at least 3t words for t ≥ 4, and at least eight for t = 3. -/
theorem three_mul_le [DecidableEq X] (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (ht : 3 ≤ t)
    (many : 1 < (A \ B).card) (right : ¬ B ⊆ A) :
    3*t - 1 ≤ A.card ∧ (4 ≤ t → 3*t ≤ A.card) := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨i, both⟩ := split_two sep many
    obtain ⟨z, zb, za⟩ := not_subset.mp right
    have lo := (h.cell i false).add_two_le sep (by omega) (both false)
    have hi := (h.cell i true).add_two_le sep (by omega) (both true)
    have total := count w A i
    have opp := not_subset_cell (w := w) (i := i) zb za rfl
    have base := (h.cell i _).two_mul_le sep (both _) opp
    have strict := fun h3 : 3 ≤ t => (h.cell i _).two_mul_add_one_le sep h3 (both _) opp
    cases val : w z i <;> rw [val] at base strict <;> omega

end SameWeakPatterns

private theorem not_subset_of_card_eq_ne (eq : A.card = B.card) (ne : A ≠ B) :
    ¬ A ⊆ B := fun sub => ne (eq_of_subset_of_card_le sub eq.ge)

/-- Equality of cardinalities makes two distinct supports incomparable. -/
theorem weakPatternBound : WeakPatternBound X I := by
  intro w sep t A B eq ne h
  have left := not_subset_of_card_eq_ne eq ne
  have right := not_subset_of_card_eq_ne eq.symm ne.symm
  exact ⟨h.two_mul_le sep left right, fun ht => h.two_mul_add_one_le sep ht left right⟩

/-- At the first possible collision size 2t+1, every indistinguishable pair
of distinct supports differs by replacing exactly one word. -/
theorem SameWeakPatterns.boundary [DecidableEq X] (h : SameWeakPatterns w t A B)
    (sep : Function.Injective w) (ht : 3 ≤ t) (size : A.card = 2*t+1)
    (eq : A.card = B.card) (ne : A ≠ B) : (A \ B).card = 1 := by
  obtain ⟨x, xa, xb⟩ := not_subset.mp (not_subset_of_card_eq_ne eq ne)
  have pos := card_pos.mpr (show (A \ B).Nonempty from ⟨x, mem_sdiff.mpr ⟨xa, xb⟩⟩)
  by_contra! bad
  have := (h.three_mul_le sep ht (by omega) (not_subset_of_card_eq_ne eq.symm ne.symm)).1
  omega

variable {V : Type*} [LinearOrder V]

/-- Each coordinate of the comparison code is a binary test of a pair-menu winner. -/
theorem rankComparisonBit_eq_true (r : Equiv.Perm V) (a b : V) :
    rankComparisonBit r (a,b) = true ↔ rankMenuChoice r (rankPairMenu a b) = b := by
  simp [rankComparisonBit, rankMenuChoice_pair_eq_right_iff]

/-- Pair comparisons separate permutations of a finite ordered type. -/
theorem rankComparisonBit_injective [Finite V] :
    Function.Injective (rankComparisonBit (V := V)) := by
  intro r s same
  apply rank_eq_of_comparisons r s
  intro a b
  have bit := congrFun same (a,b)
  simpa [rankComparisonBit] using bit

/-- Identification by sets of comparison patterns, without their frequencies. -/
theorem greedyRankWeak [Finite V] : GreedyRankWeak V := by
  intro t A B eq same small
  by_contra ne
  obtain ⟨base, strict⟩ := weakPatternBound rankComparisonBit
    rankComparisonBit_injective t A B eq ne same
  omega

end RankingsWithoutFrequencies.Foundations.Choice
