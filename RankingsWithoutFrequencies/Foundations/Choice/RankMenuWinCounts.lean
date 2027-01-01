module

public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuWinCountsStatement
public import RankingsWithoutFrequencies.Foundations.Choice.RankMenuProbes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Sym.Card

@[expose] public section

/-! Win counts determine every reply of a common-ranking table. This is the
necessity direction of Graham, Yao and Yao (1980), Section 7, Theorem 11,
attributed to Fredman. Khanna, Putterman and Song (2026), Lemma 3.9, use the
result to count possible set-maximum tables. -/

namespace RankingsWithoutFrequencies.Foundations.Choice

open Finset

/-- The win count can be read directly by filtering the indexed replies. -/
theorem rankMenuWinCounts_eq_card_filter {I V : Type*} [Fintype I] [DecidableEq V]
    (replies : I → V) (v : V) :
    rankMenuWinCounts replies v = (univ.filter (fun i => replies i = v)).card := by
  rw [rankMenuWinCounts, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr
    (p := fun i => v = replies i) (q := fun i => replies i = v) fun i _ => eq_comm)

/-- Equal win histograms give equal totals for every score of an alternative. -/
theorem sum_eq_of_rankMenuWinCounts_eq {I V A : Type*} [Fintype I] [DecidableEq V]
    [AddCommMonoid A] {first second : I → V} (counts : rankMenuWinCounts first = rankMenuWinCounts second)
    (score : V → A) : (∑ i, score (first i)) = ∑ i, score (second i) := by
  have winners : (univ : Finset I).val.map first = univ.val.map second :=
    Multiset.ext.2 (congrFun counts)
  have total := congrArg (fun s : Multiset V => (s.map score).sum) winners
  simp only [Multiset.map_map, Function.comp_def] at total
  exact total

/-- Any family encoded injectively by its win histograms has at most
as many members as winner multisets of the given size. -/
theorem rankMenuWinCounts_card_bound {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (tables : Set (I → V)) (injective : Set.InjOn rankMenuWinCounts tables) :
    Nat.card tables ≤ (Fintype.card V + Fintype.card I - 1).choose (Fintype.card I) := by
  classical
  let encode (t : tables) : Sym V (Fintype.card I) :=
    ⟨(univ : Finset I).val.map t.val, by simp⟩
  have inj : Function.Injective encode := by
    intro s t h
    apply Subtype.ext
    apply injective s.property t.property
    funext v
    exact congrArg (fun z : Sym V (Fintype.card I) => z.val.count v) h
  calc
    Nat.card tables ≤ Nat.card (Sym V (Fintype.card I)) :=
      Nat.card_le_card_of_injective encode inj
    _ = _ := by rw [Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card]

variable {I V : Type*} [Fintype I] [Fintype V] [LinearOrder V]

/-- An exact winner table is the unique feasible table with its win counts. -/
theorem rankMenuWinCount_reconstruction : RankMenuWinCountReconstruction I V := by
  intro menus r replies feasible counts
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let score (v : V) : ℕ := (e (r v)).val
  have score_injective : Function.Injective score :=
    Fin.val_injective.comp (e.injective.comp r.injective)
  have bound (i : I) : score (replies i) ≤ score (rankMenuChoice r (menus i)) :=
    e.monotone ((rankMenuChoice_wins r (menus i)).2 _ (feasible i))
  have total := sum_eq_of_rankMenuWinCounts_eq counts score
  funext i
  apply score_injective
  exact (sum_eq_sum_iff_of_le (fun i _ => bound i)).1 total i (mem_univ i)

/-- The win-count map is injective on the attainable table family. -/
theorem rankMenuWinCounts_injOn (menus : I → RankMenu V) :
    Set.InjOn rankMenuWinCounts (rankMenuTables menus) := by
  rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ counts
  exact rankMenuWinCount_reconstruction menus s _ (fun i => (rankMenuChoice_wins r (menus i)).1) counts

/-- A size-`m` winner multiset encodes an attainable table on `m` menus. -/
theorem rankMenuTable_count_bound : RankMenuTableCountBound I V := by
  intro menus
  exact rankMenuWinCounts_card_bound _ (rankMenuWinCounts_injOn menus)

end RankingsWithoutFrequencies.Foundations.Choice
