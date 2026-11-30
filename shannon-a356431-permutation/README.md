# Shannon’s permutation conjecture for A356431

Start with 1 and 2. At each subsequent step take the smallest unused positive integer that shares a factor greater than 1 with both the previous term and its number of positive divisors. Scott R. Shannon conjectured that every positive integer appears exactly once. The proof below establishes this for every index. The separate prediction that the only fixed points are 1 and 2 remains open. [Original OEIS entry](https://oeis.org/A356431)

## Proof

Write τ(v) for the number of positive divisors of v. Sufficiently large multiples of vτ(v) guarantee that a successor exists. Freshness gives distinctness and implies that the sequence eventually exceeds each fixed bound.

Call a term v *active* when τ(v) is even. A prime pair (p,q) *recurs* when infinitely many terms v satisfy both p dividing v and q dividing τ(v). For a recurring pair, every common multiple m of p and q occurs. Otherwise m would be eligible after each of those infinitely many terms, forcing arbitrarily late successors to be at most m.

Suppose no pair recurs. In particular the visited active even numbers are bounded, because (2,2) does not recur. Consider an active v, its successor w, and a prime p dividing both. The value 2p must occur somewhere. To see this, suppose 2p never occurs. It was eligible at v, so w is a positive multiple of p smaller than 2p. Thus w equals p. At p the same 2p remains eligible since τ(p) equals two. The next term must again equal p, contradicting freshness. For odd p, the forced number 2p is even and has four divisors. The bound on active even numbers therefore bounds every such p, including p = 2 after increasing the bound if needed. If infinitely many active terms occurred, one of these finitely many p would divide infinitely many of them, making (p,2) recurrent. Hence all visited active terms are bounded by some C.

Now consider any transition from v to w. Choose primes p dividing both v and w, and q dividing both τ(v) and w. If p equals q, the candidate p is eligible and divides w. If they differ, the candidate pq is eligible and divides w. In either case the candidate must occur. If it has yet to occur when w is chosen, greediness forces w to equal it. The candidate has either two or four divisors and is therefore active. Its bound C bounds both p and q. There are infinitely many transitions and only finitely many pairs within the bound, so some pair recurs. This contradicts the supposition.

Finally fix a recurring pair (p,q) and any prime r. Set d = pqr. For every sufficiently large prime t, the integer x = d·t^(r−1) occurs because it is a multiple of both p and q. These x are divisible by r. Since t is coprime to d, they have τ(d)·r divisors, also divisible by r. Thus (r,r) recurs, and every multiple of r occurs. This accounts for all integers above one, and one is an initial term.

## Verification

[Permutation.lean](Permutation.lean) contains the sequence definitions and the entire argument. From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run the following command using the path to this repository.

```sh
lake env lean /path/to/maths/shannon-a356431-permutation/Permutation.lean
```

The kernel reports that `DualDivisorRule.permutation` uses `propext`, `Classical.choice` and `Quot.sound`. The equivalent H1 submission passed the official local Left to Solve checker. The sequence definition follows Sudharsan Rajendiran’s formalization, and the finite-prefix lemmas adapt the project proof of A353989. [Formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a356431.lean) · [A353989 proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a353989.lean)
