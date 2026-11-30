# Exact ternary Hankel determinants at orders 13 through 19

Pontus von Brömssen listed six finite predictions in January 2026, conditional on conjectures about sign matrices. Exhaustion over the full alphabet $\{-1,0,1\}$ gives the predicted values unconditionally at orders 13 through 15. The same search also determines both extrema at the next four orders. The adjacent orders 10 through 12 were confirmed by Bert Dobbelaere in 2019. [Maximum sequence A034918](https://oeis.org/A034918) · [Negated minimum sequence A034917](https://oeis.org/A034917)

| Order | Minimum | Maximum |
| --- | ---: | ---: |
| 13 | −14,929,920 | 14,929,920 |
| 14 | −68,853,760 | 53,747,712 |
| 15 | −390,905,856 | 390,905,856 |
| 16 | −2,283,077,632 | 2,363,752,448 |
| 17 | −14,260,174,848 | 14,260,174,848 |
| 18 | −124,581,314,560 | 91,809,906,688 |
| 19 | −865,782,202,368 | 865,782,202,368 |

## Reproduce both extrema

From this directory with GCC or Clang and a scratch output directory, run

```sh
c++ -std=c++17 -O3 verify.cpp -o /tmp/hankel-extrema
/tmp/hankel-extrema 13 14929920
/tmp/hankel-extrema 14 53747712
/tmp/hankel-extrema 15 390905856
/tmp/hankel-extrema 16 2283077632
/tmp/hankel-extrema 17 14260174848
/tmp/hankel-extrema 18 91809906688
/tmp/hankel-extrema 19 865782202368
```

The second argument requests every branch that can attain at least that absolute determinant. Both reported extrema achieve this threshold at each order. The program prints an attaining word for each sign. In a word $w$ of length $2n-1$, the matrix entry at zero-indexed $(i,j)$ is $w_{i+j}$. [Exact verifier](verify.cpp)

## Why the search is exhaustive

Each antidiagonal receives one of the three permitted entries. Starting from a central complete row, the program extends the word outward one antidiagonal at a time. It fixes the first nonzero entry on each parity of antidiagonal to be positive. Conjugation by the diagonal matrix with entries $(-1)^i$ flips the odd positions and preserves the determinant. Negating the entire word flips both parities, preserving the determinant for even order and exchanging its signs for odd order. The verifier restores both signs at odd order.

If $k$ rows are complete, let $G_k$ be their Gram matrix. Orthogonal projection gives
$$
|\det H|^2\leq\det G_k\prod_{i\ \mathrm{remaining}} (n-z_i),
$$
where $z_i$ counts already assigned zeros in remaining row $i$. Each new row multiplies the squared volume by at most its squared norm. If the completed rows are dependent, every extension has zero determinant. This bound covers every possible continuation and the pruning comparison is strict, so equality cases survive.

Fraction-free Bareiss elimination computes the Gram minors and the signed determinant at a surviving leaf. Through order 15 the verifier also checks that the final Gram determinant equals the signed determinant squared. At larger orders it bounds the first 14 rows by their exact Gram determinant and every remaining row by its squared norm, then evaluates the full matrix determinant when the bound permits. All pruning comparisons use integers. For the supported range through order 20, stored Gram minors are bounded by $15^{15}$ or $20^{14}$, including mixed minors by Cauchy–Schwarz on row volumes. Both fit in signed 64 bits, and twice their squares fit in signed 128 bits. The row-norm product is at most $20^{20}$.

An independent enumeration using rational projection bounds found the same extrema at orders 13 through 16. FLINT independently verified the attaining words at orders 16 through 19, and direct enumeration of all ternary words agreed with the integer verifier at orders 1 through 5. These finite computations leave Shallit's conjecture over all orders open. The values use the OEIS definition of Hankel matrices.
