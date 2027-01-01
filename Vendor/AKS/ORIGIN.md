# Vendor/AKS

This directory contains a minimal vendored subset of [`girving/aks`](https://github.com/girving/aks) pinned at commit `c7fb62ed80a4a610f87f34db0082cadbd7c00c9f`.

## Licence and Attribution

- **Licence:** `Apache-2.0` (full text reproduced in [`LICENSE`](LICENSE)).
- Copyright remains with the upstream authors and copyright holders named in the source files and notices.

## Local Modifications

Compared with the pinned upstream commit, the files included here carry packaging, documentation and toolchain changes. The statements used in the proof are unchanged.

1. Internal imports and namespaces are remapped under `Vendor.AKS.*`.
2. Lean 4 module headers (`module`, `public import`, `@[expose] public section`) are added for compatibility with the Lean 4.37.1 module system.
3. Minimal elaboration adjustments are applied where required for Lean 4.37.1 / Mathlib compatibility.
4. Comments in the bags, expander, halver and separator modules omit obsolete proof status notes and references to files outside this distribution.

5. The subset omits the unused `abs_one_add_rootOfUnity` in `MGG/Spectral.lean`. The Fourier argument uses `norm_one_add_ω_inv` from `MGG/DFT.lean`.

## Included Modules

- `Bags/Defs.lean`
- `Bags/Depth.lean`
- `Bags/Filter.lean`
- `Bags/Network.lean`
- `Bags/Params.lean`
- `Bags/SepBridge.lean`
- `Bags/Sizes.lean`
- `Bags/Sorts.lean`
- `Bags/Source3.lean`
- `Bags/SplitCard.lean`
- `Bags/Strange.lean`
- `Bags/Subtree.lean`
- `Bitonic/Bitonic01.lean`
- `Bitonic/CompareLayer.lean`
- `Bitonic/Correctness.lean`
- `Bitonic/Defs.lean`
- `Bitonic/Depth.lean`
- `Bitonic/LayerExec.lean`
- `Bitonic/Shrink.lean`
- `Graph/Contract.lean`
- `Graph/Graph.lean`
- `Graph/Regular.lean`
- `Graph/Square.lean`
- `Graph/Walk.lean`
- `Halver/Defs.lean`
- `Halver/Empty.lean`
- `Halver/FromExpander.lean`
- `Halver/General.lean`
- `Halver/Mixing.lean`
- `Halver/Mono.lean`
- `Halver/Quotient.lean`
- `Halver/Tanner.lean`
- `Konig/Coloring.lean`
- `Konig/ContractedBipartite.lean`
- `Konig/Defs.lean`
- `Konig/Hall.lean`
- `Konig/Matching.lean`
- `MGG/DFT.lean`
- `MGG/Defs.lean`
- `MGG/Spectral.lean`
- `MGG/WalkExpansion.lean`
- `MGG/Young.lean`
- `MGG/YoungAssembly.lean`
- `MGG/YoungDefs.lean`
- `Misc/Fin.lean`
- `Misc/Floor.lean`
- `Misc/Log.lean`
- `Seiferas.lean`
- `Separator/Defs.lean`
- `Separator/Family.lean`
- `Separator/FromHalver.lean`
- `Separator/FromHalverDefs.lean`
- `Separator/General.lean`
- `Separator/SepProof.lean`
- `Sort/Bipartite.lean`
- `Sort/Build.lean`
- `Sort/Defs.lean`
- `Sort/Depth.lean`
- `Sort/Displaced.lean`
- `Sort/Monotone.lean`
- `Sort/Perm.lean`
- `Sort/Shrink.lean`
- `Sort/ZeroOne.lean`
- `ZigZag/RVWBound.lean`
- `ZigZag/RVWInequality.lean`
