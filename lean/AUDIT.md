# Kernel axiom audit

Lean reported dependencies for 8 distinct declarations in 8 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AlbertCyclicSeven.lemma_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `AlbertCyclicSeven.lemma_2_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `AlbertCyclicSeven.lemma_3_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `AlbertCyclicSeven.lemma_4_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `AlbertCyclicSeven.lemma_5_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `AlbertCyclicSeven.theorem_A` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `AlbertCyclicSeven.theorem_A_K2_step` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `AlbertCyclicSeven.theorem_B` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
