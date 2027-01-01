module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankRound

@[expose] public section

/-! # Simulating an individual procedure on a nonempty population -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset WeakBatch RankingsWithoutFrequencies.Foundations.Sequence
open scoped Classical

namespace WeakJoin

variable {X I : Type*} {w : X → I → Bool} {L : Finset I}
    {t k d : ℕ} {W : Set (Finset X)} {p : Lists L}

/-- Process a fixed extension in at most n rounds. This also covers
the two rounds that advance all individual decision trees by one step. -/
theorem read_rounds (width : Admissible t k) (size : Sizes W k t)
    (known : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    (Y : Finset I) (n : ℕ) (len : Y.card ≤ n*t) :
    Solves w W (fun A => Covers (profiles w (L ∪ Y) A) (tolerance t k))
      t (min 1913 ((k+1)*t) * n) := by
  induction n generalizing Y with
  | zero =>
    have empty : Y = ∅ := card_eq_zero.mp (by simpa using len)
    rw [empty,union_empty]
    exact Solves.constant p known
  | succ n ih =>
    obtain ⟨U,sub,count⟩ := exists_subset_card_eq (min_le_right t Y.card)
    have batch := count.le.trans (min_le_left _ _)
    have rest : (Y \ U).card ≤ n*t := by
      rw [card_sdiff_of_subset sub,count]
      rw [Nat.succ_mul] at len
      omega
    rw [Nat.mul_succ]
    refine follow (ih _ rest) (fun _ h => h) (k := min 1913 ((k+1)*t)) le_rfl ?_
    intro q
    have plan := weakJoinRound w t k (L ∪ (Y \ U)) U q width batch
    obtain ⟨T,cost,ok⟩ := relax plan
      (min_le_min_left 1913 (Nat.mul_le_mul_left (k+1) batch))
    have eq : L ∪ (Y \ U) ∪ U = L ∪ Y := by
      rw [union_assoc,sdiff_union_of_subset sub]
    have step : Solves w {A | A ∈ W ∧ Covers (profiles w (L ∪ (Y \ U)) A) (tolerance t k) q}
        (fun A => Covers (profiles w (L ∪ (Y \ U) ∪ U) A) (tolerance t k))
        t (min 1913 ((k+1)*t)) :=
      ⟨T,cost,fun A ha => (ok A ⟨(size A ha.1).1,(size A ha.1).2,ha.2⟩).1⟩
    rw [eq] at step
    exact step

/-- After the initial list, each step of the remaining individual
trees requests at most k coordinates across the current support. -/
theorem simulate_rounds (width : Admissible t k) (size : Sizes W k t)
    (known : ∀ A ∈ W, Covers (profiles w L A) (tolerance t k) p)
    {T : (↥L → Bool) → QueryTree I Bool X} (idn : Identifies w W L T d) :
    Solves w W (fun A out => out = A) t (min 1913 ((k+1)*t) * (2*d)) := by
  induction d generalizing W L with
  | zero => simpa using at_end idn size known
  | succ d ih =>
    by_cases live : W.Nonempty
    case neg => exact Solves.constant ∅ fun A ha => (live ⟨A,ha⟩).elim
    obtain ⟨A,ha⟩ := live
    have few := ((known A ha).close_bound (size A ha).1).2
    have keep (x) (hx : x ∈ possible W) : code w L x ∈ close k p := by
      obtain ⟨B,hb,mem⟩ := hx
      exact ((known B hb).close_bound (size B hb).1).1 (mem_image_of_mem _ mem)
    obtain ⟨Y,batch,R,next⟩ := advance_all idn (close k p) few keep
    have plans := read_rounds width size known Y 2 (batch.trans width.2.1)
    rw [Nat.mul_succ 2 d, Nat.mul_add, Nat.add_comm (min 1913 ((k+1)*t) * (2*d))]
    refine follow plans (fun _ h => h) (k := min 1913 ((k+1)*t) * (2*d)) le_rfl ?_
    intro q
    refine ih (p := q) (T := R) (fun B hb => size B hb.1) (fun _ h => h.2) ?_
    rintro x ⟨B,hb,mem⟩
    exact next x ⟨B,hb.1,mem⟩

end WeakJoin

open WeakJoin

/-- A nonempty population starts with one certain empty word. This
removes the need for an initial query even when the fixed list is empty. -/
theorem weakJoinSimulation {X I : Type*} : WeakJoinSimulation X I := by
  intro w t k d L T width trees
  let W := {A : Finset X | A.Nonempty ∧ A.card ≤ k ∧ (k ≤ t+1 ∨ A.card = k)}
  have size : Sizes W k t := fun _ h => h.2
  let p : Lists (∅ : Finset I) := ({fun _ => false},∅)
  have known (A) (ha : A ∈ W) : Covers (profiles w ∅ A) (tolerance t k) p := by
    obtain ⟨x,hx⟩ := ha.1
    have only (v u : ↥(∅ : Finset I) → Bool) : v = u :=
      funext fun i => (notMem_empty _ i.2).elim
    exact ⟨fun v _ => mem_image.mpr ⟨x,hx,only _ v⟩,
      fun v _ => mem_union_left _ (mem_singleton.mpr (only v _)),by simp [p]⟩
  have len : L.card ≤ t*(L.card ⌈/⌉ t) := (ceilDiv_le_iff_le_mul width.1).mp le_rfl
  have plan := read_rounds width size known L (L.card ⌈/⌉ t) (by rw [Nat.mul_comm]; exact len)
  rw [empty_union] at plan
  rw [Nat.mul_add]
  refine follow plan (fun _ h => h) (k := min 1913 ((k+1)*t) * (2*d)) le_rfl ?_
  intro q
  exact simulate_rounds width (p := q) (T := T) (d := d)
    (fun A ha => size A ha.1) (fun _ h => h.2) (fun x _ => trees x)

end RankingsWithoutFrequencies.Foundations.Choice
