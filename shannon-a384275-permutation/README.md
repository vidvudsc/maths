# Shannon’s permutation conjecture for A384275

Scott R. Shannon’s sequence starts with 1, 2, 4. Each subsequent term is the least unused positive integer that shares a factor greater than 1 with the previous term and also with an earlier term. Shannon conjectured in 2025 that every positive integer occurs exactly once. The Lean proof establishes this for the sequence defined by the original rule. His separate prediction that the only fixed points are 1, 2 and 9 remains open. [Original OEIS entry](https://oeis.org/A384275)

## Proof

The sequence can always take another step. A sufficiently large even multiple of the current term shares a factor with that term and with the earlier term 2. Each step uses a fresh integer. Consequently, for any bound, all sufficiently late terms exceed it.

Say a prime *recurs* if it divides infinitely many terms. If a prime p recurs, every positive even multiple m of p occurs. Otherwise, after any sufficiently late multiple of p, the missing m would still be eligible, using 2 as its earlier term. The greedy rule would make the next term at most m. This contradicts eventual growth beyond m.

Suppose there are only finitely many even terms, all at most B. The preceding argument excludes every recurring prime, since a recurring prime would supply arbitrarily large even multiples. Choose a position so late that no prime at most B divides any subsequent term. Consecutive terms there share some prime p, necessarily greater than B. The even number 2p has never occurred and never will. It was eligible when the second term of this pair was chosen, so that term is a positive multiple of p smaller than 2p. It must equal p. The following term must again be a positive multiple of p, and the same eligible candidate 2p forces that term to equal p as well. This contradicts freshness.

There are therefore infinitely many even terms. Applying the recurring-prime argument to 2 gives every even positive integer. Each prime p now recurs because all even multiples of p occur. Fix any m greater than 2 and any prime p dividing m. Once an earlier multiple of p has occurred, m is eligible after each later multiple of p until it is used. The same bound on the next term forces m to occur. The initial terms account for 1 and 2, and freshness gives uniqueness.

## Verification

[Permutation.lean](Permutation.lean) contains the sequence definitions and the entire proof. From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run the following command with the path to this repository.

```sh
lake env lean /path/to/maths/shannon-a384275-permutation/Permutation.lean
```

The file prints the axioms of `ShannonPermutation.permutation`. The kernel reports `propext`, `Classical.choice` and `Quot.sound`. The equivalent Left to Solve submission file passed its official local checker for step H1. The definitions follow Sudharsan Rajendiran’s formalization. The finite-prefix lemmas build on the repository proof of A353989, and the recurring-prime argument follows the EKG proof strategy. [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a384275.lean) · [A353989 proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a353989.lean) · [Lagarias, Rains and Sloane, The EKG Sequence](https://arxiv.org/abs/math/0204011)
