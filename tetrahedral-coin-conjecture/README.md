# Mathar’s tetrahedral coin recurrence (OEIS A069761)

Start with coin denominations 4, 10, 20 and 35. The largest total they cannot make is 41. Indeed 41 is odd, and after taking a 35 the remaining 6 is impossible. The totals 42, 43, 44, 45 are possible (use 3·10+3·4, 35+2·4, 2·20+4, and 35+10 respectively). Adding 4 repeatedly covers every larger total.

Now let the coins vary. Put T(n)=n(n+1)(n+2)/6, and let a(n) be the largest total that cannot be made with any number of coins T(n), ..., T(n+3), for n≥2. In August 2025 R. J. Mathar posted a conjectured recurrence and generating function for a(n). Both follow from an earlier theorem. [OEIS entry](https://oeis.org/A069761) · [Robles-Pérez and Rosales, Proposition 12](https://arxiv.org/pdf/1706.04378#page=9)

## Proof

On each of the six residue classes of n modulo 6, Proposition 12 gives a polynomial of degree four for a(n). To see precisely what matters, each formula is a sum of three affine multiples of shifted tetrahedral numbers, minus one shifted tetrahedral number. In the six cases, the triples of slopes of those affine multipliers, in the order printed in the paper, are

    (1/3, 1, 1/2), (1, 1/2, 1/3), (1, 1/3, 1/2),
    (1/3, 1/2, 1), (1/3, 1/2, 1), (1, 1/3, 1/2).

Each shifted tetrahedral number has leading term n³/6. Every residue polynomial therefore has the same coefficient of n⁴, namely (1 + 1/2 + 1/3)/6 = 11/36.

Write D(n)=a(n)−4a(n−6)+6a(n−12)−4a(n−18)+a(n−24). All five arguments have the same residue. The fourth backward difference with step six kills terms of degree below four and sends n⁴ to 4!·6⁴. Consequently D(n)=9504 for **every n≥26**. Subtracting D(n−1) gives D(n)−D(n−1)=0 for **every n≥27**. Expanding this identity gives exactly Mathar’s recurrence. This also explains why taking a fourth difference and then a one-step difference works.

## Generating function

Let A(x) be the sum of a(n)xⁿ for n≥2. The recurrence proves that (1−x)(1−x⁶)⁴ A(x) is a polynomial of degree at most 26. To identify it exactly, only a(2) through a(26) are needed. The accompanying checker computes them from the coin definition. Modulo the smallest coin m it finds the least achievable total d in each residue using shortest paths with positive coin values as edge lengths. In that residue d−m is the last missed integer because every d+jm for j≥0 is achievable. Taking the maximum yields a(n).

The coefficients of the numerator from degree 2 through 26, in order, are

    41, 208, 4, 600, 390, 328, 884, 1608, 282, 1680, 804, 496, 772,
    768, 144, 312, 102, 40, 32, 8, 2, 0, 0, 0, −1.

These are exactly the OEIS numerator coefficients after normalizing the denominator to have constant term 1. Run `python3 check.py` from this folder to reproduce the finite arithmetic. The degree bound above proves equality of the complete generating functions.

This resolves the two formulas as posted. The essential number-theoretic result about these coin sets was already proved by Robles-Pérez and Rosales.
