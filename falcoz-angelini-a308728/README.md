# Angelini–Falcoz digit-sum-prime conjecture

Start with 1. Choose the least unused positive integer whose decimal digit sum, added to that of the previous term, gives a prime. Eric Angelini and Jean-Marc Falcoz conjectured in 2019 that every positive integer appears exactly once. The argument below deduces their conjecture from the published theorem on almost equal prime summands. [OEIS A308728](https://oeis.org/A308728) · [Matomäki, Maynard and Shao, Theorem 1.1](https://arxiv.org/abs/1610.02017)

## Two consequences of the prime summand theorem

Apply Theorem 1.1 with exponent 3/5. Every sufficiently large odd n is the sum of three primes, each within n^(3/5) of n/3. We need two consequences.

1. For large odd n, all three primes can be taken between 0.29n and 0.38n. This follows because n^(3/5)/n tends to zero.
2. For each positive integer J and every sufficiently large d there is a prime p in (d, d + d/J]. Choose the odd n nearest to 3(d + d/(2J)). Its distance from this center is at most one. Each of the three primes differs from d + d/(2J) by at most 1/3 + n^(3/5), which is less than d/(2J) for sufficiently large d at fixed J.

## Proof of the permutation claim

Write D(x) for the decimal digit sum. Every step has an eligible positive integer. For a term with digit sum a, choose a prime p > a and an integer with digit sum p − a. Appending zeros supplies infinitely many eligible values. The rule therefore generates an infinite sequence of distinct positive integers.

**An omitted integer forces more omissions.** Suppose z is omitted. If d + D(z) is prime, every term with digit sum d has a successor at most z. Distinct terms have distinct successors, so at most z such terms appear. If also z < 10^(Kd), take L = 10^K + 1. In each of d consecutive blocks of L decimal digits, place exactly one 1, allowing leading zeros. This gives L^d > z distinct positive integers of digit sum d below 10^(Ld). At least one is omitted.

**A uniform bound works for every digit sum.** Fix an omitted y and put a = D(y). First consider positive d with d + a odd. Let T be a threshold for the first prime estimate and let P be a prime between X and 2X, where X = 100(d + a + T + 1). Bertrand’s postulate supplies P. Apply the first estimate to n = 2P + d + a to get n = p + q + r. Set

    b = r − a,    c = P − b,    f = p − d,    e = P − f.

Along the path a, b, c, e, f, d the successive sums are r, P, q, P and p. The middle identity follows from p + q + r = 2P + d + a. Since d + a < P/100, the bounds 0.29n ≤ p,r ≤ 0.38n put b, c, e and f strictly between P/5 and P. Also f ≤ 200(a + T + 2)d.

The omission argument now traverses the path. For the first edge use y < 10^((y+1)b). At each following edge u to v with u ≤ Cv, an omitted value below 10^(Ku) gives one below 10^((10^(KC)+1)v). The three internal edges allow C = 5, and the last allows C = 200(a + T + 2). Thus a single exponent constant works for every d of the chosen parity.

Choose an odd prime larger than a + 2. Its difference with a is a positive digit sum of the opposite parity. Apply the first omission argument once to get an omitted seed of that digit sum. Repeating the path argument from this seed and taking the larger constant gives K such that **every positive d has an omitted representative below 10^(Kd)**.

**The sequence would have to stay bounded.** Take J = 10(K + 1), let N be a threshold for the second prime estimate, and put H = (K + 1)(2N + 4). If a term is below 10^H, its digit sum d is at most 9H. For d ≥ N the estimate gives a prime p > d with J(p − d) ≤ d, hence K(p − d) ≤ H. For d < N, Bertrand’s postulate at d + 1 supplies a prime with p − d ≤ 2N + 4, which gives the same bound. In either case an omitted representative of digit sum p − d is an eligible next term below 10^H. The greedy successor is at most that representative. Starting at 1, every term would remain below 10^H. This contradicts distinctness, proving the conjecture.

## Verification

[Reduction.lean](Reduction.lean) includes the sequence definitions and checks the argument from the published theorem at exponent 3/5 all the way to bijectivity. Its final theorem takes the statement of Theorem 1.1 at that exponent as an explicit hypothesis. Lean verifies both prime estimates from this hypothesis as well as their application to the sequence. The proof of Theorem 1.1 itself is supplied by the paper. The official checker accepted the reduction, and the submission is available for review. [Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/132361) · [Published paper](https://doi.org/10.1112/plms.12040)

With Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
lake env lean /path/to/maths/falcoz-angelini-a308728/Reduction.lean
```
