# Shallit’s conjecture fails at order 20

Jeffrey Shallit conjectured on January 16, 2026 that, at every order other than two, some Hankel matrix with entries in $\{-1,1\}$ attains the maximum determinant over Hankel matrices with entries in $\{-1,0,1\}$. At order 20 the following ternary word gives a determinant of $19^{10}=6{,}131{,}066{,}257{,}801$. Exhaustive enumeration shows that every sign-only Hankel matrix of this order has strictly smaller **absolute** determinant. This disproves the conjecture even without knowing the exact ternary maximum. [Original conjecture and definition, OEIS A034918](https://oeis.org/A034918)

```text
--+++---+-+0++++-++-++---+++-+-0----+--
```

Interpret the signs as $-1$ and $+1$. For $0\le i,j<20$ put $H_{ij}=w_{i+j}$, starting at position zero. Each row has exactly one zero and the rows are orthogonal, so $HH^T=19I$. Exact signed determinant evaluation gives the positive sign. Negacyclic conference matrices are a classical construction. The comparison against **all** sign-only Hankel matrices is what yields the disproof. [Conference-matrix literature](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2554FF758BCD1E5ACD5CC6F535C039DE/S0008414X00053827a.pdf/orthogonal-matrices-with-zero-diagonal-ii.pdf)

## Verify the witness

From this folder, run `python3 -B witness.py`. The standard-library checker verifies the Gram matrix and computes the signed determinant by exact elimination. The Lean file independently checks the Hankel property, ternary entries, an explicit zero, the Gram identity and the signed determinant. It verifies an integer triangular factorization after swapping the same two rows and columns. With Lean 4.33.1 and mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean /absolute/path/to/ShallitHankel.lean` from that mathlib environment. The kernel audit reports only `propext`, `Classical.choice` and `Quot.sound`. The universal sign-matrix exclusion is checked separately by the two programs below. [Python witness](witness.py) · [Lean witness](ShallitHankel.lean)

## Reproduce the sign-matrix exclusion

Run these commands from this folder with GCC or Clang, using an existing scratch directory for the binaries.

```sh
c++ -O3 -std=c++17 ../hankel-determinant-extrema/verify.cpp -o /tmp/shallit-gram
/tmp/shallit-gram 20 6131066257801 --signs

c++ -O3 -std=c++17 projection.cpp -o /tmp/shallit-projection
/tmp/shallit-projection
```

1. **Exact Gram minors.** The first verifier reports zero matrices reaching the threshold and 65,706,892 pruned branches. As each whole row becomes known it computes the exact Gram determinant of up to 14 completed rows by fraction-free elimination. For $k$ such rows and Gram matrix $G_k$, orthogonal projection gives $|\det H|^2\le\det(G_k)20^{20-k}$. It discards a branch only if this upper bound is strictly below $19^{20}$. At surviving complete words it computes the signed determinant exactly. Stored Gram minors have absolute value at most $20^{14}$ by Cauchy–Schwarz on row volumes. Twice the square of this bound fits in a signed 128-bit integer. [Integer verifier](../hankel-determinant-extrema/verify.cpp)
2. **Rational projections.** The second verifier starts at a different central row and expands in a different order. For each completed row it proposes rational coefficients with denominator 64 for a linear combination of preceding rows. Any such choice gives an upper bound on the squared distance to their span. The verifier computes the residual in integers, rounds its squared length **up** to a multiple of $1/4$, and caps it at the squared row norm 20. It multiplies these upper bounds and allows 20 for each unassigned row. Floating point only proposes coefficients. Every pruning decision uses integer arithmetic, and the largest possible scaled bound is $80^{20}<2^{128}$. The run checks 262,144 symmetry-normalized central rows. It evaluates 492 surviving matrices by exact signed elimination and finds zero reaching the threshold. [Projection verifier](projection.cpp)

Both programs cover the $2^{39}$ sign words through exact symmetry and branching. Conjugation by the diagonal matrix with entries $(-1)^i$ flips the odd antidiagonals and preserves the determinant. Negating the full matrix preserves its determinant because its order is even. Together these operations allow the first assigned sign on each parity to be fixed to $+1$. The initial row has 18 remaining free signs. Every later sign is allowed to be positive or negative until a certified upper bound excludes the entire branch.

The Left to Solve statement for A034918 uses reflection across the antidiagonal. The OEIS entry requires entries to be constant along each antidiagonal. The counterexample and both searches use the OEIS definition. [Existing statement review](https://github.com/lefttosolve2/open-math-agents/issues/111356)
