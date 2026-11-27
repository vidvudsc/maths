# A counterexample to pure periodicity of the Morse-link numbers

Gao and Gu state in Conjecture 4.7 that the Morse-link numbers L_n modulo 3^r are purely periodic with period 2·3^(r−3) for every r≥3. Take indices starting at n=1. Their Theorem 4.8 proves *eventual* periodicity with a period dividing that value. Postnikov's earlier Conjecture 4.3(1) uses the word “periodic”; the disproof here concerns the explicit pure-periodicity formulation in Gao and Gu. [Gao and Gu, §4](https://arxiv.org/pdf/1908.03914) · [Postnikov, §4](https://math.mit.edu/~apost/papers/morse-brief.pdf)

**At r=7 the predicted period is 162, but L₁ ≡ 1 and L₁₆₃ ≡ 730 modulo 2187.** More strongly, from index 1 the sequence has no period of any length modulo 3^r for any r≥7.

## Proof

A Dyck path of length 2n starts and ends at height zero, takes steps of size one, and stays at or above zero. An up-step starting at height h has weight (2h+1)²; a down-step has weight one. L_n is the sum of the products of step weights over the paths. This is the weighted Catalan interpretation in the cited papers.

A path that reaches height 8 incurs at least one factor at each of heights 1, 4 and 7. Their weights are 9, 81 and 225, with total 3-adic valuation 2+4+2=8. Thus every such path contributes zero modulo 3⁷. Keep heights 0 through 7, and group steps in pairs. At even times the possible heights are 0, 2, 4 and 6. In that order the matrix of transitions, with entries reduced modulo 2187 and the starting height indexing the row, is

    M = [1     9     0     0]
        [1    34  1225     0]
        [0     1   130  1053]
        [0     0     1   290].

For example, from height 2 the two paths returning to height 2 have weights 9 and 25. The path to height 4 has weight 25·49. The desired L_n is the top-left entry of M^n modulo 2187. Direct powering gives the following first rows:

| n | Height 0 | Height 2 | Height 4 | Height 6 |
|---:|---:|---:|---:|---:|
| 1 | 1 | 9 | 0 | 0 |
| 2 | 10 | 315 | 90 | 0 |
| 163 | 730 | 1467 | 729 | 0 |
| 164 | 10 | 315 | 90 | 0 |

The entries at n=1 and n=163 disprove the proposed pure period. Equality of the entire rows at n=2 and n=164 proves L_(n+162)≡L_n for every n≥2 by further multiplication by M. This tail has least period 162. Indeed every proper divisor divides 81 or 54, and L₈₃≡973 and L₅₆≡739 both differ from L₂≡10. A least period divides every period of an infinite periodic sequence, by Euclidean division.

If any period existed starting at index 1, it would be a multiple of 162, because it would also be a period of that tail. For every positive multiple P of 162 one has L_(1+P)≡L₁₆₃≡730. Thus no such period exists. Reduction modulo 2187 now rules out pure periodicity for every higher power of three as well. The eventual-period theorem is consistent with this calculation.

For completeness the same matrix reduced modulo 3^r gives the predicted pure periods 2, 6, 18 and 54 for r=3,4,5,6 respectively. The verifier checks equality of the state rows at indices 1 and 1+P and excludes the maximal proper divisors using scalar entries at index 2.

## Reproduce

Run `python3 -B verify.py`. It uses only the Python standard library. The first computation sums paths step by step with unbounded integers and without a modular height cutoff. The second independently uses binary exponentiation of the four-state matrix. They agree on both residues. This establishes the counterexample to the stated conjecture; priority has not been established.
