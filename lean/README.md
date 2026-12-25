<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000324](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000324&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_albert-cyclic-generation-prime-seven/
<!-- LIVE-LINKS-END -->

# Lean proofs: cyclic generation of the 7-torsion of the Brauer group in positive characteristic

The paper's link is on the [front page of this repository](../README.md).

This folder proves in Lean 4 both main theorems of the paper—Theorem A (`AlbertCyclicSeven.theorem_A`) and Theorem B (`AlbertCyclicSeven.theorem_B`)—as well as Lemmas 2.1, 2.2, 3.1, 4.1, and 5.1 and the Milnor `K₂` descent step `AlbertCyclicSeven.theorem_A_K2_step`. Every theorem is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with no `sorry` and no custom axioms. Theorem A takes two published textbook theorems from Gille and Szamuely (2006, `[GS]`) as explicit named hypotheses (`CharSevenCyclicGeneration` in characteristic 7 and `MerkurjevSuslinSeven` on `L = F(ζ₇)` in characteristic `≠ 7`); all Section 6 Galois cohomology descent and all Milnor `K₂` descent steps are proved in Lean.

[`RegistryChallenge.lean`](RegistryChallenge.lean) contains the pure-Mathlib definitions and statements of `theorem_A` and `theorem_B` compared by `lake comparator`. An unmodified 198-file transitive slice of the Apache-2.0 Tau Ceti library is vendored under `TauCeti/` for the internal proof of `theorem_A` (see [`THIRD_PARTY.md`](../THIRD_PARTY.md)).

What is proved, what is outside the formalization, and how the definitions correspond to the paper: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each mapped theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 8 distinct declarations across 8 mapped rows (2 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
