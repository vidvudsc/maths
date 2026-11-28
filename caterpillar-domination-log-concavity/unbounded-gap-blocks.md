# Arbitrary gap lengths by composition and majorization

**Theorem (proposed computer-assisted proof).** The domination polynomial of a caterpillar has log-concave coefficients in each of the following cases.

* Every support carries at least six leaves. All gap lengths are arbitrary.
* Every positive gap has at least 27 bare spine vertices. All positive leaf counts are arbitrary.

Both statements allow any number of supports. An edge between two adjacent supports can be cut because both endpoints must be dominated within their own stars. The original polynomial is the product of the component polynomials. An isolated star has omission polynomial (1+x)ᵃ+x, which is log-concave by the binomial inequalities. We therefore treat components with strictly positive gaps and at least two supports. These are partial results toward [Du, Heilman and Panova, Remark 3.4](https://arxiv.org/html/2605.02193v1#S3).

## Cutting before a support

We use the [marked boundary construction](one-and-three-site-gaps.md). Here x records omissions, and y homogenizes. The two possible weights for omitting a support at a marked incidence are H=2 and L=−1. A selected support always takes weight one. A support uses mark exponent zero for H and one for L. An adjoining gap uses the complementary exponent. In matrix terms, if G is the physical two-by-two gap table (selected, omitted), the outgoing end multiplies G by the transpose of V⁻¹ where V=[[1,1],[L,H]]. Joining complementary exponents recovers the physical counts. We suppress constant positive scale factors. An external support mark can be closed by a nonnegative linear form assigning probabilities 2/3 and 1/3 to the two weights, with mean one.

A forward block consists of a support with a leaves and the entire gap of length r after it. Its two marks therefore have opposite encodings. Joining successive blocks gives the ordinary omission polynomial when the ends are closed. Our local assertions are the following.

1. A forward block is denormalized Lorentzian for all a≥6 and r≥1. For a in 1 through 5 the proof certifies all r except the entries of the table below.
2. A single support with this pair at both ends is denormalized Lorentzian for every a≥25. A standalone marked gap of every length r≥3 has the same property.
3. A terminal block consisting of one support of size 6≤a≤24, its gap, and a final support of size 1≤b≤6 with no exterior mark on the far end is denormalized Lorentzian for all r≥1. For 1≤a≤5 and 1≤b≤6 it is certified at all r≥27. A single terminal support works at all a≥7.

| Leaves a | Positive gap lengths excluded by the forward-block certificate |
| ---: | --- |
| 1 | 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 20, 23, 26 |
| 2 | 1, 2, 3, 4, 5 |
| 3 | 1, 2 |
| 4 | 1 |
| 5 | 1 |

If there is a support with at least 25 leaves, use it as the central singleton. Orient both sides inward, giving each remaining support its next gap. Otherwise orient from one end to the other. Close with a terminal singleton if the last support has at least seven leaves, or use the last two supports as a terminal block. In either case the assertions cover both families in the theorem. Products, identification of variables and coefficient extraction preserve the denormalized Lorentzian property. The resulting bivariate polynomial has an interval of nonzero, log-concave coefficients. Reversal returns the dominating-set counts by size. [Brändén, Leake and Pak, Section 4](https://www.math.ucla.edu/~pak/papers/BCT8.pdf)

## A single kernel for an unbounded gap

Let z record distance, U=z+z²+z³, U₂=z+z² and P=1+U. For a gap of r bare sites with k≥1 selections, adjoin the two neighboring support positions as sentinels. The k+1 successive distances sum to r+1. The k−1 interior distances range from one to three. An end distance ranges from one to three if its support is selected and from one to two otherwise. The conditional count is the coefficient of z^(r+1) in the product of these slot polynomials.

After multiplication by V⁻¹, the endpoint polynomials for a standalone gap are, up to one common scalar,

    E₀(z) = (H−1)(z+z²)+H z³,
    E₁(z) = (1−L)(z+z²)−L z³.

They have positive coefficients at all three distances. In the verifier these and the boundary polynomials below are doubled. If the starting omission rank corresponds to K selections in the gap, the Hessian entry after t additional omissions (0≤t≤2) is therefore the coefficient of z^(r+1) in

    T U^(2−t) Eₚ E_q,       T=U^(K−3).

This formula is used for r≥9 at ranks where the pivot can be nonzero, so K≥3. All four marks have the same interval of feasible ranks, since their endpoint polynomials have the same support. Ranks with K<3 and r≥9 yield zero derivatives. Lengths below nine are checked directly.

For the forward block K counts selected vertices in the support, its leaves and its outgoing gap. Define

    Bₐ,ₚ(z)=Pᵃ+wₚ U₂,       w₀=H, w₁=L.

For r≥3 and K≥a+3 the entry at t additional omissions is

    [z^(r+1)] U^(K−a−3) U^(2−t) Bₐ,ₚ E_q.

Indeed selecting the support and j leaves consumes j+1 selections and gives the cap-three end factor U, cancelling one power of U. Summing binom(a,j) then gives Pᵃ. Omitting the support consumes a selections, has weight wₚ and gives the cap-two factor U₂. If the selected-support term would leave zero selections in the gap, the cancelled expression has degree at most three in z and contributes zero for r≥3.

For a terminal block replace E_q by B_b=Pᵇ+U₂ and the common power by U^(K−a−b−3). This follows by the same calculation at the other end. A term leaving zero selections gives zero when r≥3. For example when both supports are selected the two U factors cancel the putative U⁻¹ for that term, leaving a polynomial of degree three.

A fixed number e of extra factors U may be moved from the common power into each local entry. Use e=8 for a=1, e=4 for a=2 and e=2 for a=3 in a forward block, and zero otherwise. For terminal blocks use e=8 if a=1 and zero otherwise. Absorb the terminal B_b into T. At every b=1 through 6 its coefficients are positive on their interval and log-concave by exact check. Thus T always has log-concave coefficients on an interval, by convolution.

For a forward block, all lengths r≤3(a+3+e) are checked directly for bounded a. For a terminal block use 3(a+b+3+e). Beyond these bounds every nonzero starting rank has enough selections for the common power. One way to see this is that at most three bare vertices can be dominated by each bare selection and at most two by the external supports. For r≥3 each additional-omission entry is then covered by the displayed slot formula. All four marks have the same full interval of omitted ranks from zero through a+r−floor(r/3), adding b in a terminal block. In fact Bₐ,ₚ has full support from zero through 3a except for a=1 and wₚ=−1, where it equals 1+z³. The long-gap formula at the pivot contains at least two powers of U, so this hole disappears on multiplication. The least and greatest possible z exponents in the pivot product are K−a and 3K for a forward block, or K−a−b−1 and 3K−3 for a terminal block. Requiring r+1 to lie in the resulting interval gives precisely the stated omission ranks. The homogenized box in the omission and mark exponents is M-convex.

## A finite sign certificate for all common factors T

Let Xᵢ=[z^(r+1−i)]T; zero extension and reversal preserve interval-supported log-concavity. Every local Hessian entry is a linear form in the Xᵢ, regardless of r or K. A homogeneous minor expands into monomials indexed by sorted tuples of length at most four. If two such tuples have the same index sum and the prefix sums of the first are all at least those of the second, the first product of X entries is at least the second. This follows from concavity of log X on its positive interval (the majorization inequality). When the second product is positive, all indices of the more balanced first tuple are also in that interval. If the second product is zero, the inequality is immediate.

For each index sum the verifier pays every negative monomial coefficient with positive monomial coefficients from more balanced tuples. It checks both the prefix comparisons and the available integer amounts. This proves the polynomial is nonnegative for every permissible T. For tuples of length two or three, only the smallest and largest indices need be compared. For length four the checker uses bipartite flow and verifies the resulting transport.

The coordinates of the homogeneous Hessian are y,x and the unpinned marks. With pivot w=W(k,p,q)>0, testing all principal minors that include y, with sign (−1)^(size−1), is equivalent by the Schur complement to at most one positive eigenvalue. The standalone gap verifier uses these minors directly. For 1≤a≤5 the forward and terminal checkers use either direct minors or the following smaller comparisons.

Write x₁ for the y,x entry, x₂ for the x,x entry, and A=x₁²−w x₂. For one unpinned mark write b for the y,mark entry, e for the x,mark entry, and E=x₁b−we. The integer transports prove

    A≥0,    |E|≤3b x₁/8,    x₁|E|≤b A.

Consequently E²≤3b²A/8, including when x₁=0. With two marks write their y entries as b,c and their common entry as h. Another comparison gives |bc−wh|≤bc/4. In minus the Schur complement multiplied by w, the mark submatrix has diagonal b²,c² and off-diagonal bc−wh. Scaling the two directions to diagonal one gives a least eigenvalue at least 3/4. The squared norm of the two scaled x couplings is at most 2(3/8)A, so the full matrix is positive semidefinite, including the case A=0. The one-mark case follows from the same bound. The direct-minor method also covers a=1 when the stronger separate comparisons would fail.

## Large leaf counts and verification

For a≥25 and r≥3, join an independently certified singleton and standalone gap. At a singleton the marked coefficients are binom(a,k)+1_{k=1}wₚw_q. The exceptional Hessians only occur at k=0,1. The verifier proves their cleared principal minors by nonnegative forward differences through degree 18 starting at a=25, as in the [single-gap block calculation](one-and-three-site-gaps.md).

For r=1,2 allow every a≥6 directly, and use r=0 to check the terminal singleton at a≥7 (the dummy gap separates completely). At each r the selected-support baseline is certified at a=6 and grows by multiplication by x+y. The omitted-support contribution has degree at most r+1. At k≤r+1 each local entry has degree at most k+2 in a. The cleared three-by-three Schur determinant has degree at most 6(k+2), and the smaller minors satisfy this bound as well. Nonnegative forward differences of these polynomials certify every subsequent integer by Newton expansion. Positive support at the base and the coefficient tests maintain the full box.

Run the following in this folder.

```sh
python3 -B arbitrary_gap_factors.py
python3 -B shifted_gap_blocks.py
```

The first verifier also checks the endpoint formula in 4,324 entries per weight pair against bare-word dynamic programming. The second checks 400 support-and-gap distance counts against the omission recurrence and all coefficients from 60 seeded trees against an independent rooted-tree recurrence. The status of the unrestricted conjecture remains open here.
