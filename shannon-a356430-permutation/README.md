# Shannon’s permutation conjecture for A356430

Start with 1 and 2. At each subsequent step take the smallest unused positive integer that shares a factor greater than 1 with the previous term’s number of positive divisors. Scott R. Shannon conjectured that every positive integer appears exactly once. The proof below establishes this for every index. The separate prediction that the only fixed points are 1, 2 and 9 remains open. [Original OEIS entry](https://oeis.org/A356430)

## Proof

Write τ(v) for the number of positive divisors of v. The sequence can always continue by using a sufficiently large multiple of τ(v). Since all its values are distinct, its terms eventually exceed any fixed bound.

Say that a prime p recurs if it divides τ(v) for infinitely many terms v. If p recurs then every positive multiple m of p occurs. Otherwise m remains eligible after every such v, and arbitrarily late terms would be at most m.

Some prime must recur. Suppose otherwise. If arbitrarily large prime terms occurred, 2 would recur because every prime has exactly two divisors. Hence all prime terms are bounded by some B. Beyond some common index, no prime at most B divides any divisor count of a term. Choose a term v beyond that index and let w be its successor. Some prime p divides both w and τ(v). This p exceeds B, so p itself has never appeared. It was an eligible choice for w, making w at most p. Since w is a positive multiple of p, w equals p, contradicting the bound on prime terms.

Fix a recurring prime p and any prime q. All positive powers of p occur because they are multiples of p. Among them are the infinitely many powers with exponent qj−1, for positive integers j with qj−1 positive. Each has qj divisors, so q recurs. Every integer greater than one is a multiple of some prime, and the initial term is one.

## Verification

[Permutation.lean](Permutation.lean) contains the sequence definitions and the entire argument. From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run the following command using the path to this repository.

```sh
lake env lean /path/to/maths/shannon-a356430-permutation/Permutation.lean
```

The kernel reports that `DivisorRule.permutation` uses `propext`, `Classical.choice` and `Quot.sound`. The equivalent H1 submission passed the official local Left to Solve checker. The sequence definition follows Sudharsan Rajendiran’s formalization, and the finite-prefix lemmas adapt the project proof of A353989. [Formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a356430.lean) · [A353989 proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a353989.lean)
