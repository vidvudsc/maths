# A minimizing Hankel matrix with a zero entry

In 2017 Jean-François Alcover proposed that the matrices minimizing the determinant in OEIS A034917 have no zero entries. Read as a claim about every minimizer, this fails at order three. A Hankel matrix has constant antidiagonals. Its entries here can be −1, 0 or 1. [OEIS A034917](https://oeis.org/A034917)

$$
H=\begin{pmatrix}0&-1&1\\-1&1&1\\1&1&1\end{pmatrix},
\qquad \det H=-4.
$$

Here is a short proof of minimality. Over the entire cube of real three-by-three matrices with entries in $[-1,1]$, the determinant has a minimum at a sign matrix. Holding all other entries fixed, one can move any entry to an endpoint without increasing the determinant. In a sign matrix subtract the first row from each of the other two. Their entries are then even, so the determinant is a multiple of four. Hadamard's inequality bounds its absolute value by $3\sqrt{3}<8$. Thus every matrix in the cube has determinant at least −4, and the displayed Hankel matrix attains that bound.

The all-signs example obtained by replacing the top-left zero by 1 also has determinant −4. The weaker existence of an all-signs minimizer holds at this order. Shallit's existence conjecture for maxima at all orders other than two remains open here. The separate Left to Solve formalization for A034917 uses reflection across the antidiagonal. Its published order-two disproof concerns that different class. [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a034917.lean)

## Kernel verification

With Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` available on the Lean path, run from this directory

```sh
lean AlcoverHankel.lean
```

Lean checks the determinant, the zero entry, the constant-antidiagonal property, and the lower bound for every admissible matrix. The finite lower bound also has a direct kernel proof by enumeration of the five independent entries. The final axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. [Lean proof](AlcoverHankel.lean)
