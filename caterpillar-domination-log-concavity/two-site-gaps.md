# Two bare vertices in every gap and arbitrary leaf counts

**Theorem (proposed computer-assisted proof).** Suppose consecutive supports of a caterpillar are separated by exactly two bare spine vertices. The number of dominating sets is log-concave in their size for every spine length and every choice of the positive leaf counts. Neither the leaf counts nor the distances from the ends of the coefficient sequence have a size cutoff.

The proof keeps the actual omission bits of the two intervening bare vertices when it cuts between supports. Keeping just the two support requirements lost the Lorentzian property in the [earlier factorization](requirement-factors.md).

## Cutting and joining blocks

Use x for an omitted vertex and y for homogenization. Partition the supports into consecutive nonempty blocks. Inside a block with h supports and leaf counts a₁,…,aₕ, sum over statuses sᵢ∈{0,1}, with 1 meaning selected. For a fixed status string, the omitted supports contribute x^(h−Σsᵢ), and the leaves give (1+x)^(Σaᵢsᵢ). Every internal gap contributes (1+x)² if both neighboring supports are selected and 1+2x otherwise. Indeed omitting both bare sites needs both supports, while selecting either bare site dominates both.

Expose the two bare omission bits just outside each end of the block. If both bits at an end are one, require the adjacent support of this block to be selected. Let F_ℓᵣ(x) be the resulting interior sum, where ℓ,r are these two requirements. At a shared gap, the two neighboring blocks together impose exactly the physical domination conditions.

Assign each shared gap to one of its two blocks for counting its omitted vertices. For each of the four boundary bits at a block introduce its own variable uᵢ locally. If the block pays for this boundary pair, encode an actual omission bit b by the exponent 1−b of uᵢ and include xᵇ. At an unpaid pair encode b by exponent b and include no x. For fixed exponents p∈{0,1}⁴ let c be the number of paid omissions. The polynomial in x for this boundary assignment is xᶜF_ℓᵣ(x). Sum over the assignments with monomial uᵖ and homogenize to total degree

    D = Σaᵢ + 2(h−1) + 4.

All exponents of y are nonnegative. With every support selected, all interior leaves and all interior bare sites are free. This term alone has the same support as the full homogeneous polynomial, since omitting a support costs one omission and forces at least one leaf selected. More explicitly the baseline is

    (x+y)^(Σaᵢ+2(h−1)) ∏_paid (x+uᵢ) ∏_unpaid (y+uᵢ).

Its support is M-convex: it is a product of linear forms with nonnegative coefficients, hence denormalized Lorentzian.

At an internal boundary identify the variables from the two appearances of each bare site and extract exponent one for each. Complementary encodings enforce identical physical bits, and precisely one block counts each omission. At the external ends fix fictitious bits to zero by extracting their corresponding exponents. Specializing y=1 then gives the full omission polynomial. Denormalized Lorentzian homogeneous polynomials are closed under products, identifying variables and extracting a coefficient in one variable. In two variables the property is equivalent to ordinary coefficient log-concavity on an interval, including monomial shifts. It remains to verify the property for the blocks used below. [Brändén, Leake and Pak, Proposition 4.2, Proposition 4.6 and Lemmas 4.7–4.8](https://www.math.ucla.edu/~pak/papers/BCT8.pdf)

## Which blocks suffice

A single support with a≥3 works for every choice of paid ends. So does any block of three supports whose leaf counts are all in {1,2}. A block of one or two supports with counts in {1,2} works when both ends are unpaid. These are the local assertions certified below.

Keep each support with at least three leaves as its own block. In each maximal run of smaller supports take consecutive triples, followed by a block of size one or two if needed. Two blocks requiring unpaid ends cannot be neighbors, since different maximal runs have a large support between them. Assign each shared gap to a neighboring block that allows payment. These assignments can be made independently. This partition establishes the theorem from the local assertions.

## Exact Hessian certificate

For each block let W(k,p) be the coefficient with x exponent k and four mark exponents p after suppressing y. Normalize by dividing homogeneous coefficients by their exponent factorials. For a derivative of order D−2 with x exponent k and mark exponents p, the constant Hessian H of the remaining quadratic has entries obtained by incrementing the two indicated coordinates in W. Incrementing the y coordinate leaves (k,p) unchanged. Factorials cancel exactly. The support condition was checked above, so Lorentzianity asks that H have at most one positive eigenvalue for every derivative. Derivatives using a mark more than once vanish.

The verifier uses integer determinants. For nonzero H, its entries are nonnegative, so with v the all-ones vector, μ=vᵀHv>0. Change basis to v and the five standard vectors for x and the marks. The Schur complement at μ must be negative semidefinite. Equivalently, for every nonempty subset I of those five coordinates, the determinant of the bordered submatrix on (v,I) times (−1)^|I| must be nonnegative. This equivalence follows from the principal-minor test and μ>0. All the same checks pass for H=0. The code computes the 31 bordered determinants by fraction-free elimination.

The small blocks and all single leaf counts 3 through 7 are checked at every feasible derivative. At a single support with a≥8 the baseline coefficient is binom(a,j), where j=k−c. The only possible extra term is at j=1 and is present only if neither neighboring pair requires the support. Incrementing any of the five recorded coordinates increases j by zero or one when the resulting mark assignment is allowed. The Hessian therefore agrees with the baseline unless j∈{−1,0,1}. The baseline itself is denormalized Lorentzian by product closure. For each exceptional j and mark pattern the Hessian entries are polynomials in a of degree at most three, because their binomial indices are at most three. A bordered determinant for I has degree at most 3(|I|+1). The verifier checks that every forward difference through this degree at a=8 is nonnegative. Newton's expansion proves the sign for every integer a≥8.

Run `python3 -B two_site_gaps.py`. The checker verifies 7,248 finite Hessians and 5,177 univariate polynomial inequalities. It also compares the glued block polynomial, including both external boundaries, with a separate rooted-tree recurrence on 60 seeded examples. Radix encoding with base larger than the number of vertex subsets makes this a comparison of every coefficient.
