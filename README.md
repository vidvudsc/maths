# Maths

Chat solve some conjectures, make no mistakes.

Proofs and counterexamples for conjectures about integer sequences, digit reversal, trees, Morse link numbers and tetrahedral coins. Each folder gives the original statement, the argument and commands to reproduce the checks.

GPT-6.2 Astra was used in this project to develop and check arguments and prepare the verification materials. The results are presented for independent review. Historical priority has not been established.

| Conjecture | Result | What you can verify |
| --- | --- | --- |
| [Shallit’s Hankel maximizers](shallit-hankel-maximizers/) | Disproved at order 20. A ternary Hankel determinant exceeds every sign-only Hankel determinant. | Two exhaustive verifiers and an explicit conference matrix. |
| [Alcover’s Hankel minimizers](alcover-hankel-minimizers/) | The universal no-zero claim fails at order three. | Lean checks a minimizing matrix with a zero entry. |
| [Hankel determinant extrema](hankel-determinant-extrema/) | Both extrema determined at every order from 13 through 19. | Exact exhaustive verification over ternary Hankel matrices. |
| [Kurkov’s extended Stirling triangle A358631](kurkov-a358631/) | All four identities proved for every index. | Lean verifies the individual rows, alternating sums, generating polynomials and totals by binary weight. |
| [Hoft’s run-length conjecture A395533](hoft-a395533/) | Disproved. The first exact 14-run starts before the first exact 13-run. | Two exhaustive integer scans give both first occurrences. |
| [Digit-sum multiples A380494](digit-sum-multiples-a380494/) | Every positive integer occurs exactly once. | Lean checks the complementary-digit construction and the proof of recurrence. |
| [Falcoz–Angelini digit-sum-square conjecture](falcoz-angelini-a308727/) | Every positive integer occurs exactly once. | Lean checks the digit counts, square identities and global bound. |
| [Angelini–Falcoz digit-sum-prime conjecture](falcoz-angelini-a308728/) | Every positive integer occurs exactly once, by a theorem of Matomäki, Maynard and Shao. | Lean checks the deduction from Theorem 1.1 at exponent 3/5. |
| [Shannon’s permutation conjecture for A356430](shannon-a356430-permutation/) | Every positive integer occurs exactly once. | Lean verifies the divisor-count recurrence and the permutation proof. |
| [Shannon’s permutation conjecture for A356431](shannon-a356431-permutation/) | Every positive integer occurs exactly once. | Lean verifies the divisor-count recurrence and the permutation proof. |
| [Shannon’s permutation conjecture for A384275](shannon-a384275-permutation/) | Every positive integer occurs exactly once. | Lean checks the proof from the greedy sequence definition. |
| [Gao–Gu 4.13](gao-gu-conjecture-4-13/) | Disproved. At index 785 the predicted exponent of 5 is 8 and the actual exponent is 9. The mismatch repeats every 156250 indices along this progression. | Two exact Python calculations check the first counterexample. Lean proves the infinite family from the walk recurrence. |
| [Exact eventual period of the Morse-link numbers](morse-link-exact-period/out/exact-period.pdf) | For every r ≥ 3, the least eventual period modulo 3ʳ is exactly 2 × 3^(r−3). | The paper proves the formula by induction. The [Python verifier](morse-link-exact-period/verify.py) checks the base cases and tests the shift congruence independently. |
| [Gao–Gu 4.7](postnikov-morse-link-period/) | Disproved as stated for pure periodicity. Modulo 2187 the terms at indices 1 and 163 differ, and the period of 162 begins at index 2. | A full integer path count and a four-state modular calculation reproduce the discrepancy. |
| [Reynolds’s edge contraction conjecture](edge-contraction-mode-stability/) | Disproved. Contracting one edge in a 2882-vertex tree changes the unique most frequent independent-set size from 1255 to 1253. | Two programs check the smaller witness. A second witness also has a Lean certificate. |
| [Holt’s symmetric palintiple conjecture](symmetric-palintiple-conjecture/) | Proved. In a symmetric palintiple with multiplier n, every carry is divisible by n−1. | Lean derives the divisibility from the multiplication columns and the symmetry conditions. |
| [Kendrick 39](kendrick-conjecture-39/) | Proved. Every Young graph in the stated family is isomorphic to Y(8,5). | A symbolic Python check covers every parameter. Lean checks the lemma that excludes other transitions. |
| [Kendrick 41](kendrick-conjecture-41/) | Proved. Every Young graph in the stated family is isomorphic to Y(36,10). | Lean checks the isomorphism, including its action on both pivot types. Python independently checks the transitions. |
| [Mathar’s tetrahedral coin formulas](tetrahedral-coin-conjecture/) | Proved as consequences of an earlier theorem of Robles-Pérez and Rosales. | The written proof derives the recurrence for every index in its range. Python verifies all 25 generating-function numerator coefficients. |

## Three additional questions from Kendrick

Kendrick also asked about three specific pairs of Young graphs. Two pairs are isomorphic, and the third has different counts of four-edge walks from the starting vertex to an even pivot. The [graph comparisons](kendrick-young-graph-comparisons/) contain the explicit bijections and a checker for all three answers.

## Domination polynomials

These six results include written arguments and reproducible checks. Independent mathematical review remains open.

- [Tree leaf deletion](burcroff-obrien-tree-leaf-deletion/) — An explicit tree where removing one leaf moves the unique peak from 6,229 to 6,227.
- [Galvin–Zhang Conjecture 1.8](galvin-zhang-conjecture-1-8/) — A proposed proof of ultra log-concavity for powers of paths and cycles.
- [Burcroff–O’Brien’s spider conjecture](burcroff-obrien-spider-conjecture/) — A proposed proof of unimodality and the leaf-deletion mode bound for spiders with legs of lengths one through three.
- [Caterpillar trees](caterpillar-domination-log-concavity/) — A proposed proof of log-concavity for every caterpillar. Overlap with other reported work remains under review.
- [Cartesian products of complete graphs](hamming-graph-domination-unimodality/) — A proposed proof of unimodality for every finite Cartesian product of complete graphs, including hypercubes.
- [Graphs with a universal vertex](universal-vertex-domination-unimodality/) — A proposed proof of unimodality at every order, with an extension to vertices missing at most two neighbors.

## Reproduce a result

For example, from the repository root, run the following to check the smallest counterexample to Gao–Gu 4.13 using Python 3 and its standard library.

```sh
python3 -B gao-gu-conjecture-4-13/verify.py
```

For the Lean proof of the infinite family, run the following with Elan installed.

```sh
lean +leanprover/lean4:v4.33.1 gao-gu-conjecture-4-13/Counterexamples.lean
```

The other Lean folders pin their own toolchain and mathlib revision. Their READMEs give the setup commands and identify the exact theorem checked.
