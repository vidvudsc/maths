# A leaf cluster as a denormalized Lorentzian factor

For a gap of at least two bare vertices, a chosen configuration on the gap can require its left neighboring support to be selected, its right neighbor, both, or neither. If the first two bare sites are omitted, the left support is required; similarly on the right. An interior triple of omitted bare sites is forbidden regardless of the supports. This gives a second description of the dependence between neighboring runs.

Let x count omitted vertices. A support with a≥1 leaves and no incoming requirements has omission polynomial (1+x)ᵃ+x. If either neighboring gap requires the support, only (1+x)ᵃ is available. Encode the two binary requirements by powers of u and v and homogenize with y. The resulting factor is

    Pₐ(x,y,u,v) = (x+y)ᵃ (y+u)(y+v) + xy^(a+1).

**Proposition.** Pₐ is denormalized Lorentzian for every positive leaf count a.

For a homogeneous polynomial this means dividing each coefficient by the product of its exponent factorials gives a Lorentzian polynomial. For a nonnegative polynomial it suffices that the support be M-convex and that the Hessian of every derivative of order degree minus two have at most one positive eigenvalue. Product, coefficient extraction and identifying variables preserve denormalized Lorentzianity. These facts make this a candidate local condition for a proof using compatible factors along the spine. [Brändén, Leake and Pak, Section 4](https://www.math.ucla.edu/~pak/papers/BCT8.pdf)

**Proof.** The support consists of the degree-(a+2) exponent vectors with x exponent at most a and u,v exponents at most one. The coordinate exchange property is immediate: increase any deficient coordinate and decrease any excessive one, with the reverse exchange in the other vector. Write W(k,p,q)=binom(a,k)+1_{(k,p,q)=(1,0,0)} on that box, and extend by zero outside. For the derivative indexed by x,u,v exponents (k,p,q), the y derivative is determined by homogeneity. In the Hessian of the normalized polynomial the yy entry is W, the y-i entry is Wᵢ, and the i-j entry is Wᵢⱼ, where subscripts mean incrementing the indicated coordinates. This follows by cancellation of factorials. A base outside the box gives the zero matrix. Otherwise W>0, so the Schur complement criterion asks that (W Wᵢⱼ−Wᵢ Wⱼ) on x,u,v be negative semidefinite.

If p or q is already one, or if k≥2, the extra monomial does not enter the derivatives. The matrix is diagonal with nonpositive entries by binomial log-concavity and the binary bounds. For p=q=k=0 the diagonal entries are binom(a,2)−(a+1)²,−1,−1. The x-u and x-v entries are −1 and the u-v entry is zero. Completing squares reduces the comparison to (a+1)²−binom(a,2)≥2.

For p=q=0 and k=1, put c=binom(a,2), e=binom(a,3). The matrix is

    [ (a+1)e−c²    c     c  ]
    [       c    −a²     a  ]
    [       c      a   −a²  ].

For a=1 the first row vanishes and the claim follows. For a≥2 the last two coordinates have eigenvalues −a²−a and −a²+a. Only the second, symmetric direction couples to x. The remaining determinant inequality follows from

    (a²−a)(c²−(a+1)e)−2c² = a²(a−1)²(a−2)(a+1)/12 ≥ 0.

This proves the proposition.

**Obstruction to direct multiplication.** To match a gap to its two supports, its two boundary exponents are the complements of the requirements, so that extracting degree one at each junction enforces consistency. For a gap of two bare sites, omitting zero or one requires neither support. Omitting both requires both. The homogenized gap factor is therefore

    uv(y+2x) + x²y.

Its support fails the exchange axiom. From the exponents of uvy and x²y, exchanging u for the sole deficient variable x would require the absent monomial vxy. Thus the local Lorentzian argument for leaf clusters cannot be repeated unchanged at the next gap. This obstruction is to the representation; the actual two-site gap remains covered by the combinatorial rank certificates. A gap with a single bare site also has a separate condition: when omitted it needs at least one of its two neighbors.
