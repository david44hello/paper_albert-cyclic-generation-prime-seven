# Third-party code

This repository vendors a 198-file transitive slice of the **Tau Ceti** Lean 4 library under `lean/TauCeti/`:

- **Upstream repository:** <https://github.com/TauCetiProject/TauCeti>
- **Upstream commit:** `040e460d13a512f97280ca701265d75f71114490`
- **License:** Apache License, Version 2.0 (see [LICENSE](LICENSE))
- **Copyright:** Copyright (c) 2026 The Tau Ceti contributors
- **Modifications:** None; each file in `lean/TauCeti/` is an unmodified copy from the upstream commit above, with its original license header preserved.

## Role in this repository

The vendored `TauCeti` modules are used internally by the proof of `AlbertCyclicSeven.theorem_A` in `lean/AlbertCyclicSeven/` (for the Brauer group law on central simple algebras, crossed products, continuous Galois cohomology, Kummer theory, restriction–corestriction, and cup-product projection). The challenge file [`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) imports Mathlib only and does not import `TauCeti`.
