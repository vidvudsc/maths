# A counterexample to Hoft’s conjecture for A395533

Hartmut F. W. Hoft conjectured that the first occurrence of an exact run of length $n$ in [OEIS A395533](https://oeis.org/A395533) moves strictly to the right as $n$ increases past 1. The inequality first fails at **13**. The first run of exactly 14 starts **6,298,922,580 places earlier** than the first run of exactly 13.

| Exact run length | First starting index |
| ---: | ---: |
| 10 | 43,220,379 |
| 11 | 172,187,609 |
| 12 | 2,477,402,378 |
| 13 | **11,890,646,440** |
| 14 | **5,591,723,860** |

The sequence being scanned is the number of parts in the symmetric representation of the divisor sum of each positive integer. A run starts at $k$ if the counts at $k,\ldots,k+n-1$ are odd and both adjacent counts are even. At $k=1$ only the right neighbor is required. In particular, the first thirteen entries of the 14-run do not qualify as an exact 13-run. [Original conjecture and first eleven terms](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A395/A395533.seq) · [Definition of the part count](https://oeis.org/A237271)

## How the exhaustive checks work

Both programs visit every positive index through **11,890,646,454**. They record a run only after seeing its even right neighbor. Both carry the pending run across block boundaries and reproduce all eleven values in the source.

**Signed widths.** The left half of row $n$ has one position for each positive $j$ with $j(j+1)/2\le n$. The part count is twice the number of nonzero runs in the left half, minus one if the last width is nonzero. Its parity is therefore determined by the last width. Column $j$ contributes $+1$ at multiples of odd $j$, or $-1$ at integers congruent to $j/2$ modulo even $j$. The first contributing index in either case is the triangular number $j(j+1)/2$, and the following ones come at intervals of $j$. The first program adds exactly these signed contributions and tests each resulting width for zero. [Width checker](widths.cpp) · [Left to Solve’s mathematical definition](https://github.com/lefttosolve2/open-math-agents/blob/9a09e05bde57b827074deb21116f9f3bb4740ad2/statements/oeis-a395533.lean)

**Odd factor pairs.** Write $n=2^a m$ with $m$ odd. Every odd divisor $u$ of $m$, paired with $v=m/u$, gives two factors of $2n$, namely $u$ and $2^{a+1}v$. The smaller factor is in range for the width sum because $j<2n/j$ is equivalent to $j(j+1)\le 2n$ for a divisor $j$. It contributes $+1$ when $u<2^{a+1}v$ and $-1$ otherwise. These are all the contributing columns, each counted once. Pair the choices $(u,v)$ and $(v,u)$ with $u<v$. Their contributions cancel if $v>2^{a+1}u$ and add to two if $v<2^{a+1}u$. Equality is impossible by parity. The diagonal case $u=v$ contributes one. The width is therefore nonzero exactly at products $2^a u v$ with odd $u\le v<2^{a+1}u$. The second program marks precisely those products in each block. Hoft also gave an odd-divisor criterion in 2018. [Factor checker](factors.cpp) · [OEIS A071562](https://oeis.org/A071562)

## Reproduce

Run from the repository root with Python 3 and a C++17 compiler available as `c++`.

```sh
python3 -B hoft-a395533/verify.py
```

The script compiles the two standalone programs in a temporary directory and checks each full table against the expected values. The exhaustive numerical verification is implemented in C++.

Lean separately checks both runs, all four boundary values, and the deduction of the counterexample from one finite claim that no exact 13-run starts before 5,591,723,860. The C++ scans verify that remaining claim. The Lean code evaluates the widths using certified prime factorizations. From a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, run the following. [Lean witness proofs](RunWitnesses.lean)

```sh
lake env lean /path/to/maths/hoft-a395533/RunWitnesses.lean
```
