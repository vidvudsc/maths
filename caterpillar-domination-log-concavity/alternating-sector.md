# Alternating supports at every finite order

**Theorem.** Suppose consecutive supports are separated by exactly one bare vertex and each support carries either one or two leaves, in any order. The domination sequence is log-concave. It is also log-concave when all supports carry three leaves and every gap is one. There is no minimum order assumption. Zero-length gaps may be cut first, giving products of any such components. The argument locates the nonzero polynomial roots in the sector of half-angle 60° about the negative real axis.

Write z=1+x and let Qᵢ denote the domination polynomial for the first i support groups and their intervening bare sites, divided by xⁱ. Let Pᵢ be the contribution with the ith support selected, with the same division. If that support has a leaves, P₁=zᵃ and Q₁=zᵃ+x^(a−1). For i≥2 the single new bare site can be chosen freely whenever either neighboring support is selected. This gives

    Pᵢ=z^(a+1) Qᵢ₋₁,     Qᵢ=Pᵢ+x^(a−1)(x Qᵢ₋₁+Pᵢ₋₁).

## One or two leaves, including nonperiodic assignments

Set w=1/z, v=x/z=1−w, and qᵢ=Qᵢ/Pᵢ. The initial ratio is 1+w v^(a−1), and on adding a new support its value becomes

    1+w vᵃ+w² v^(a−1)/qᵢ₋₁
      = 1+w v^(a−1)+w² v^(a−1)(1/qᵢ₋₁−1).

If Re q≥1/2 then |1/q−1|≤1. We prove that throughout |arg x|≤120°, for a=1,2,

    Re(1+w v^(a−1)) − |w² v^(a−1)| ≥ 1/2.                       (1)

This region excludes the pole x=−1. It suffices to check the rays: for any complex c with |c|≤1 apply the minimum principle to the real part of 1+w v^(a−1)+c w² v^(a−1) on the intervening sector. At infinity it tends to one, and at zero its real part is at least one. Truncation by small and large circles and then passage to the limit justifies the principle on this unbounded sector.

On the upper ray write x=t(−1+i√3), t≥0, and D=1−2t+4t²=|z|². For a=1, (1) reduces to t/D≤1/2, which follows from (2t−1)²≥0. For a=2, Re(wv)=(−t+8t²−4t³)/D² and |w²v|=2t/D^(3/2). It suffices to prove F(t)>0 and F(t)²−16t²D>0, where

    F(t)=16t⁴−24t³+28t²−6t+1.

Here is a rational positivity certificate. For a polynomial P(t)=Σᵢ cᵢtⁱ of degree n, transform t=T/(1−T) and multiply by (1−T)ⁿ. Its Bernstein coefficients on [0,1] are cᵢ/binom(n,i). Split at midpoints using de Casteljau averaging. The minimum Bernstein coefficients on the indicated intervals are

| Polynomial | Subintervals of T | Minimum coefficients in order |
|---|---|---|
| F | [0,1/4], [1/4,1/2], [1/2,1] | 7/24, 115/256, 15/16 |
| F²−16t²D | [0,1/8], [1/8,1/4], [1/4,1/2], [1/2,1] | 944745/16777216, 169721/14680064, 4153/65536, 177/256 |

The lower ray follows by conjugation. So (1) keeps Re qᵢ≥1/2 inductively, including the initial support. All Pᵢ and Qᵢ are nonzero in this region by the recurrence. This proves the sector claim.

## Three leaves at every support

Here we prove a uniform-root statement for each homogeneous a=1,2,3. Put T=z^(a+1)+xᵃ, N=x^(a−1)z^(a+1), and Rₕ=zQₕ for h≥1, R₀=1. The recurrences above give R₁=T+x^(a−1) and Rₕ=T Rₕ₋₁+N Rₕ₋₂ for h≥2, including the first dimer at h=2. Equivalently Rₕ is the determinant of

    T I + x^(a−1) e₁e₁ᵀ + i√N Aₕ,

where Aₕ is the ordinary path adjacency matrix. Expanding the last row proves this identity for either square root. At a zero take a unit complex null vector. Its inner product with this matrix times itself gives T+w₀ x^(a−1)+i s√N=0 for some real 0≤w₀≤1 and |s|≤2. Indeed w₀ is the squared modulus of the first coordinate, and the Rayleigh quotient s for Aₕ has absolute value at most two by 2|uv|≤|u|²+|v|². Thus each zero satisfies

    (z^(a+1)+xᵃ+w₀ x^(a−1))²+B x^(a−1)z^(a+1)=0,     0≤B≤4.     (2)

The verifier excludes roots of (2) on both sector-boundary rays for the whole rectangle of parameters. By conjugation one ray suffices. Substitute x=t(−1+i√3), compactify t=T'/(1−T'), and clear (1−T')^(2a+2). This gives a complex tensor-product Bernstein polynomial of degrees (2a+2,2,1) in (T',w₀,B/4). All computations use rational pairs representing u+v√(−3). When all its coefficients lie strictly on one side of a real line through zero, convexity excludes zero on that box. Recursively subdividing the unit cube gives complete covers with 58, 175 and 607 terminal boxes respectively. Run `python3 -B alternating_sector.py` to reproduce the coefficients and all exclusions with exact rational arithmetic.

For fixed a, the roots of the monic polynomial (2) vary continuously as a multiset with the parameters. Its degree stays fixed, its constant coefficient is positive, and the rectangle is connected. Thus the number of roots outside the claimed sector is constant. At w₀=1, B=0, polynomial (2) is z²(zᵃ+x^(a−1))². For a=1 its roots are −1 and −2. For a=2 and 3 the inner factor squared is the already certified polynomial for a−1 at w₀=B=0. Induction proves sector inclusion throughout the rectangle for all three a. In particular it holds for the nonzero domination roots.

Finally, a negative real root gives a positive linear factor. A conjugate pair −u±iv in this sector gives the quadratic x²+2ux+u²+v² with 4u²≥u²+v². Its coefficients are log-concave. Convolution preserves log-concavity for nonnegative interval-supported sequences by Toeplitz minors and Cauchy–Binet. The factor xʰ just shifts the ranks. This finishes the finite-order proof.
