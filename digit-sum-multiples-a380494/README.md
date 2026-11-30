# The permutation property of OEIS A380494

Start with 1. If the previous term is v, take the least unused positive multiple of D(v)+1, where D is the decimal digit sum. The OEIS entry conjectures that this sequence contains every positive integer exactly once and that its primes occur in increasing order. The proof here establishes the permutation property. The order of the primes remains open. [Original OEIS entry](https://oeis.org/A380494)

## Proof

Call D(v)+1 the base of the step after v. A step can always use a sufficiently large multiple of its base. Every value is fresh, so the sequence eventually exceeds any fixed bound.

If a base d occurs infinitely often, every positive multiple x of d appears. An omitted multiple x would force a successor at most x on infinitely many steps. Moreover, for any such multiple x, every decimal shift of x occurs. These shifts have the same digit sum, so D(x)+1 is also a recurring base.

It remains to find one recurring base. Suppose none recurs. The bases then eventually exceed every fixed threshold. Only finitely many powers of ten can occur as terms, since each one would be followed by a step with base 2. Take a sufficiently late tail of the sequence and choose a step whose base d is the minimum on that tail. Its successor w has D(w)+1 ≥ d. The minimum d can be taken arbitrarily large.

Set j = ⌊log₁₀ d⌋−1 and k = (10ʲ−1)/9. For large d we have j + 2 ≤ k and 10^(j + 1) ≤ d < 10^(j + 2) ≤ 10^k.

Consider the eligible multiple z = d(10ᵏ−1). Its digit sum is exactly 9k. Indeed, z consists of a high block d−1 and a low block 10ᵏ−d padded to k places. The two blocks are complementary to 10ᵏ−1, so their digit sums add to 9k.

Now z < 10^(k+j+2). If w < z then D(w) ≤ 9(k+j+2) ≤ 18k < d−1, contradicting the tail minimum. Thus z ≤ w. Since z was an eligible multiple at that step, it had either already occurred or was w itself. At its occurrence, the new base is 9k+1 = 10ʲ. The base itself always appears, since it is its own least positive multiple. This forces arbitrarily large powers of ten to occur, a contradiction.

Finally, from any recurring base d the earlier transfer argument makes D(d)+1 a recurring base. Above 10 this transformation strictly decreases d. From a positive single digit it advances to the next integer, so it reaches 10. Every multiple of 10 consequently appears. For each m > 1, choose a positive x with digit sum m−1. The number 10x is a multiple of 10 and has the same digit sum as x. Its decimal shifts show that m is a recurring base, hence m itself occurs. The initial term supplies 1.

## Verification

[Permutation.lean](Permutation.lean) contains the sequence and the full permutation proof. With Lean 4.33.1 in a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
lake env lean /path/to/maths/digit-sum-multiples-a380494/Permutation.lean
```

The Lean kernel reports that `DigitMod.permutation` uses `propext`, `Classical.choice` and `Quot.sound`. The equivalent submission passed the official local Left to Solve checker for H1. The tail-minimum argument draws on tmarkovich’s proof for the different suffix rule A330521. [Formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a380494.lean) · [A330521 proof](https://github.com/lefttosolve2/open-math-agents/pull/115032)
