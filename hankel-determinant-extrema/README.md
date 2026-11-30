# Exact ternary Hankel determinants at orders 13, 14 and 15

Pontus von Brömssen listed six finite predictions in January 2026, conditional on conjectures about sign matrices. Exhaustion over the full alphabet $\{-1,0,1\}$ gives the following values unconditionally. The adjacent orders 10 through 12 were confirmed by Bert Dobbelaere in 2019. [Maximum sequence A034918](https://oeis.org/A034918) · [Negated minimum sequence A034917](https://oeis.org/A034917)

| Order | Minimum | Maximum |
| --- | ---: | ---: |
| 13 | −14,929,920 | 14,929,920 |
| 14 | −68,853,760 | 53,747,712 |
| 15 | −390,905,856 | 390,905,856 |

## Reproduce both extrema

From this directory with GCC or Clang and a scratch output directory, run

```sh
c++ -std=c++17 -O3 verify.cpp -o /tmp/hankel-extrema
/tmp/hankel-extrema 13 14929920
/tmp/hankel-extrema 14 53747712
/tmp/hankel-extrema 15 390905856
```

The second argument requests every branch that can attain at least that absolute determinant. Both reported extrema achieve this threshold at each order. The program prints an attaining word for each sign. In a word $w$ of length $2n-1$, the matrix entry at zero-indexed $(i,j)$ is $w_{i+j}$. [Exact verifier](verify.cpp)

## Why the search is exhaustive

Each antidiagonal receives one of the three permitted entries. Starting from a central complete row, the program extends the word outward one antidiagonal at a time. It fixes the first nonzero entry on each parity of antidiagonal to be positive. Conjugation by the diagonal matrix with entries $(-1)^i$ flips the odd positions and preserves the determinant. Negating the entire word flips both parities, preserving the determinant for even order and exchanging its signs for odd order. The verifier restores both signs at odd order.

If $k$ rows are complete, let $G_k$ be their Gram matrix. Orthogonal projection gives
$$
|\det H|^2\leq\det G_k\prod_{i\ \mathrm{remaining}} (n-z_i),
$$
where $z_i$ counts already assigned zeros in remaining row $i$. Each new row multiplies the squared volume by at most its squared norm. If the completed rows are dependent, every extension has zero determinant. This bound covers every possible continuation and the pruning comparison is strict, so equality cases survive.

Fraction-free Bareiss elimination computes the Gram minors and, at a surviving leaf, the signed matrix determinant. The code checks exact division and checks that the determinant squared equals the final Gram determinant. All bounds and branch decisions use integers. At these orders each size-$k$ Gram minor, including mixed minors, is at most $15^k$ in absolute value by Cauchy–Schwarz on row volumes. The signed 64-bit stored entries and signed 128-bit intermediates suffice, since $15^{15}<2^{63}$ and $2\cdot15^{30}<2^{127}$.

The exact verifier reaches 52, 2,752 and 240 symmetry-normalized leaves at these orders. A second implementation using rational projection bounds produced the same extrema. These finite computations leave Shallit's conjecture over all orders open. The values here use the OEIS definition of Hankel matrices.
