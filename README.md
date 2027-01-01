# How Many Queries Recover a Set of Rankings?

A query asks up to $t$ pairwise comparisons of each of $k$ distinct rankings on $n$ names. It returns the set of joint answers, with frequencies and identities removed. For known $1\le k<n!$, put

$$h(k)=\max\left\{\lfloor\log_2 k\rfloor+1,\lceil k/2\rceil\right\}.$$

The least width allowing exact recovery is $\min\{h(k),n-1\}$. For $t\ge h(k)$, the optimal deterministic worst-case query count has order

$$1+\frac{\log(1+n/k)}{\log(1+t/(kn))}.$$

For narrower queries the size of the common part of indistinguishable populations controls how many rankings must be missed.

## Proofs in Lean

The proofs include identification and adaptive recovery for known and bounded population sizes, query rates in their stated width ranges, and the loss bounds for partial recovery. The displayed query rate starts at h(k), even when the least sufficient width is smaller. The complexity measure counts queries. The general form of Harper’s theorem is cited in the paper.

| Paper | Result | Proof |
|---|---|---|
| Theorem 1 and Section 8 | Identification, recovery, strict comparisons and insertion | [`identification_width`](Solution.lean#L215), [`strict_comparisons`](Solution.lean#L228), [`recovery_width`](Solution.lean#L236), [`insertion_budget`](Solution.lean#L248) |
| Theorem 2 | Adaptive query counts | [`query_bounds`](Solution.lean#L263) |
| Proposition 27 | Wide queries | [`wide_queries`](Solution.lean#L279) |
| Remark 26 | Randomized lower bound | [`randomized_lower`](Solution.lean#L292) |
| Theorem 4 and Propositions 13–15 | Common part, attainments and the first endpoint | [`common_part`](Solution.lean#L306), [`common_part_attained`](Solution.lean#L322), [`endpoint_overlap`](Solution.lean#L335) |
| Propositions 14 and 15 | Pairwise and minimax loss | [`pairwise_loss`](Solution.lean#L344), [`minimum_loss`](Solution.lean#L359), [`loss_beyond_radius`](Solution.lean#L370) |
| Proposition 16 | Partial recovery and square-root width | [`partial_budget`](Solution.lean#L387), [`square_root_width`](Solution.lean#L397) |

## Building the project

Use Lean 4.37.1 and the Mathlib revision in [the Lake manifest](lake-manifest.json).

```sh
lake exe cache get
lake build
```

[RankingsWithoutFrequencies.lean](RankingsWithoutFrequencies.lean) imports the supporting proofs. [Solution.lean](Solution.lean) proves the 15 statements listed in [comparator.json](comparator.json). [Challenge.lean](Challenge.lean) states the same problems using only Mathlib. Its `sorry` placeholders are for comparison. The proofs build independently of this file.

## Related work

[Mao and Wu](https://doi.org/10.1214/22-AOS2185) posed the query problem. [Eve](https://doi.org/10.5281/zenodo.25791820) established the large-$n$ thresholds, sufficiency at those widths for every $n$ and the query order at the threshold for fixed $k$.

The wide-query upper bound uses [Seiferas’s sorting networks](https://doi.org/10.1007/s00453-007-9025-6) via [Geoffrey Irving’s AKS formalization](Vendor/AKS/ORIGIN.md). The included modules retain their [Apache 2.0 license](Vendor/AKS/LICENSE).

[Formalization details](formalization.yaml) · [Apache 2.0 license](LICENSE)
