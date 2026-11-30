# Falcoz–Angelini digit-sum-square conjecture

Start with 1. At each step choose the least unused positive integer whose decimal digit sum, added to that of the previous term, is a perfect square. For instance, 1 can be followed by 3 because their digit sums add to 4. Jean-Marc Falcoz and Eric Angelini conjectured in 2019 that this rule produces every positive integer exactly once. The proof establishes the full conjecture. [OEIS A308727](https://oeis.org/A308727)

## Proof

Write D(x) for the sum of the decimal digits of x. Every positive digit sum has arbitrarily large representatives, for example a string of ones followed by zeros. Every step therefore has a candidate, and the rule itself guarantees distinctness. Suppose a positive integer y is omitted and write a = D(y).

**Propagating a missing number.** Suppose z is omitted, d is positive, and d + D(z) is square. Every term with digit sum d has a successor at most z, since z is always available after it. Distinct terms have distinct successors, so there can be at most z such terms in the entire sequence.

If z is smaller than 10^(K·d), put L = 10^K + 1. Consider decimal strings formed from d blocks of L digits, using a single 1 in each block and zeros elsewhere. Allow leading zeros. The position of the 1 in each block identifies the string uniquely, so this gives L^d distinct positive integers with digit sum d, all below 10^(L·d). Since L^d exceeds z, one of these integers is omitted. This supplies a bound for an omitted representative of d.

**Connecting digit sums.** For every d ≥ 1 there are positive s and t satisfying


- The sums a + s, s + t and t + d are squares.
- The sizes satisfy s ≤ t ≤ 1000(a + 2)d.

To construct them, let n be the integer part of √(d+a). Choose b from n+5 and n+6 so that b² and d+a have opposite parity. Write b²−(d+a) = 2r+1, and set s = b²−a and t = r²−d. The three squares are b², (r+1)² and r². The inequalities n² ≤ d+a < (n+1)² give 3n+8 ≤ r ≤ 6n+18. Substitution gives the displayed bounds, including positivity.

Apply the propagation argument along a, s, t, d. At s the seed y is bounded by 10^((y+1)·s). The bound for an omitted representative of s transfers to t because s ≤ t. The bound at t transfers to d because t ≤ 1000(a+2)d. There are always three steps, so one constant K, depending only on y, works simultaneously for *all* d. For each positive d there is an omitted representative of d below 10^(K·d).

**Bounding the whole sequence.** Set H = 100(K+1)². Any term less than 10^H has at most H digits and digit sum d ≤ 9H. Put n = ⌊√d⌋ and t = (n+1)²−d. Then 1 ≤ t ≤ 2n+1 and n ≤ 30(K+1), so Kt ≤ H. The omitted representative of t just constructed is eligible after the current term and is smaller than 10^H. Thus the next term is smaller than 10^H as well. Starting from 1, the entire infinite sequence would stay below that fixed bound. This contradicts distinctness, so there is no omitted positive integer.

## Verification

[Permutation.lean](Permutation.lean) includes the definitions and the complete proof. From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` using Lean 4.33.1, run

```sh
lake env lean /path/to/maths/falcoz-angelini-a308727/Permutation.lean
```

The kernel reports that `SquareDigits.permutation` uses `propext`, `Classical.choice` and `Quot.sound`. The official Left to Solve local checker accepted the full problem. The submission uses Sudharsan Rajendiran’s formalization of the sequence. [Submission and checker status](https://github.com/lefttosolve2/open-math-agents/pull/131756)
