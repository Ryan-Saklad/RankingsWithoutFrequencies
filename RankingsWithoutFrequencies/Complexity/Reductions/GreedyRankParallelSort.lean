module

public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankParallelSortStatement
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortLayers
public import RankingsWithoutFrequencies.Foundations.Choice.GreedyRankSortSchedule
import Vendor.AKS.Seiferas

@[expose] public section

/-! # Parallel order queries from a logarithmic-depth sorting network

The network is the Seiferas construction of logarithmic-depth sorting
networks, as formalized in Geoffrey Irving's AKS project. The depth is
computed from wire completion times. Scheduling those times and batching
consecutive layers gives the comparison-round bound of Alon, Azar and
Vishkin. This use of the depth estimate requires no bound on network size.
-/

namespace RankingsWithoutFrequencies.Complexity.Reductions

open RankingsWithoutFrequencies.Foundations.Choice RankingsWithoutFrequencies.Foundations.Choice.WeakJoin

open RankingsWithoutFrequencies.Foundations.Choice.WeakJoin.SortSchedule

namespace Sorting

/-- Seiferas's sorting networks give a single depth coefficient independent
of both the number of wires and the linearly ordered input type. -/
theorem logarithmic_networks (V : Type*) [LinearOrder V] :
    LogDepthNetworks V (141 * 10 ^ 62) := by
  intro n _
  refine ⟨(Vendor.AKS.network n).comparators.map (fun c => (c.i, c.j)), ?_, ?_⟩
  · rw [depth_map]
    exact Vendor.AKS.network_depth_le n
  intro x
  rw [exec_map]
  exact Vendor.AKS.network_sorts n V x

end Sorting

open Sorting

/-- The parallel sorting estimate, with a constant uniform in the domain. -/
theorem greedyRankParallelSort : GreedyRankParallelSort :=
  parallelSort_uniform_of_ordinary (D := 141 * 10 ^ 62)
    (fun W _ => ordinaryLogDepthSort_of_networks (logarithmic_networks W))

end RankingsWithoutFrequencies.Complexity.Reductions
