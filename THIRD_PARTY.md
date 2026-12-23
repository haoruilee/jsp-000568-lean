# Third-Party Notices

This repository is licensed under the Apache License, Version 2.0 (the "License", see `LICENSE`).

## Formal Library Dependencies (Vendored Minimal Pure-Mathlib Slices)

- **`leanprover-community/mathlib4`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `v4.36.0`)
  - License: Apache License 2.0.
- **`google-deepmind/formal-papers`** (`PaperLib`) at commit `91adefe6461210c45db016e24d90cbff62062886`
  - License: Apache License 2.0 (`licenses/FormalPapers-Apache-2.0.txt`).
  - Scope: **17** unmodified `.lean` files providing the unconditional Siegel–Walfisz theorem for primes in arithmetic progressions (`PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz`) and its transitive `PaperLib` dependencies.
- **`TauCetiProject/TauCeti`** at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
  - License: Apache License 2.0 (`licenses/TauCeti-Apache-2.0.txt`).
  - Scope: **70** unmodified `.lean` files providing Mertens' estimates, prime tails, Abel summation, and the transitive `TauCeti` import closure of the vendored `PaperLib` modules.
- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/697.lean`, `FormalConjecturesForMathlib/Data/Set/Density.lean`)
  - License: Apache License 2.0 (Copyright 2026 The Formal Conjectures Authors).
  - Reference specification for `Set.partialDensity`, `Set.HasDensity`, `Erdos697.density_exists`, `Erdos697.δ`, `Erdos697.hasDensity_δ`, `Erdos697.erdos_697.variants.delta_lt`, `Erdos697.erdos_697.parts.i`, and `Erdos697.erdos_697.parts.ii`.

## Mathematical Source

- **R. R. Hall**, *On some conjectures of P. Erdős in Astérisque. I*, J. Number Theory 42 (1992), no. 3, 313–319 (`doi:10.1016/0022-314X(92)90096-8`, `[Ha92]`, Erdős Problem #697).
  Clean-room Lean 4 proof establishing both `α < 1 / log 2 → δ(m, α) → 0` and `α > 1 / log 2 → δ(m, α) → 1`, together with `density_exists` and `delta_lt`.
