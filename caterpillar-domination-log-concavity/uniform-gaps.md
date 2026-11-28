# One bare vertex per gap and an arbitrary common leaf count

For any integers h,a≥1, take h supports in a path, place one bare vertex between consecutive supports, and attach a leaves to each support. The whole domination sequence is log-concave, at every rank and every order. The conclusion also holds if one endpoint bears a+1 leaves and all other supports bear a. This proof uses finite integer certificates for inequalities in an unbounded parameter.

## A determinant with an endpoint correction

Use y for the number of omitted vertices. Put K=(1+y)ᵃ, L=(1+y)K, T=L+y, N=y²L, B=K+y and J=y²K. If Qᵢ counts configurations on i supports and Pᵢ counts those with the last support selected, P₁=K and Q₁=B. For i≥2, Pᵢ=LQᵢ₋₁. When the new support is omitted its leaves are selected. The new bare site can be selected for any preceding configuration, and can be omitted if the previous support was selected. Thus Qᵢ=TQᵢ₋₁+y²Pᵢ₋₁. In particular Q₂=TB+J.

Let U₀=1, U₁=T and Uₘ=TUₘ₋₁+NUₘ₋₂. For h≥2 set m=h−1. Then Qₕ=BUₘ+JUₘ₋₁. If the first endpoint has a+1 leaves, its initial values are Q₁=T and P₁=L, giving Qₕ=Uₕ. With a single support the star case also follows directly.

Let Aₘ denote the ordinary m-vertex path adjacency matrix. The tridiagonal determinant of T I+i√N Aₘ is Uₘ, by expansion at one end. Its eigenvalues come from the real symmetric path matrix. Those are 2cos(jπ/(m+1)) for j=1,…,m, as follows by inserting the sine eigenvectors. Pair opposite eigenvalues. Each pair contributes a factor H=T²+λN, with λ∈(0,4), and an unpaired zero eigenvalue contributes H=T. For a quadratic factor put R=T; for a zero mode put R=1.

The endpoint diagonal entry of the inverse is Uₘ₋₁/Uₘ by cofactors. By spectral expansion it is Σⱼ αⱼ Rⱼ/Hⱼ, where αⱼ are the squared endpoint coordinates of the unit eigenvectors, combined for each pair. The path sign symmetry gives the two opposite eigenvectors equal squared endpoint coordinates. Thus αⱼ≥0 and Σ αⱼ=1. The computation for real y>0 implies the rational identity. Consequently

    Qₕ = Σⱼ αⱼ (Uₘ/Hⱼ)(B Hⱼ + J Rⱼ).

Only a bounded number of factors need comparing in any product of two summands, independently of the spine length.

## Local comparisons suffice

Write Eⱼ=B Hⱼ+J Rⱼ. The local assertions below hold for every a≥1, every zero mode and all independent quadratic parameters in [0,4].

1. Each Hⱼ and Eⱼ is log-concave.
2. For two distinct factor indices put X=H₂E₁ and Y=H₁E₂. For every k,
   
       XₖYₖ ≥ Xₖ₋₁Yₖ₊₁,      XₖYₖ ≥ Yₖ₋₁Xₖ₊₁.

All these polynomials have positive coefficients on an interval starting at zero. X and Y are each log-concave by convolution. The displayed inequalities imply XᵢYⱼ₋₁≥Xᵢ₋₁Yⱼ for i<j by decreasing successive ratios in Y, and likewise with X,Y exchanged. Zero extension handles the ends (the two degrees agree). Thus the symmetric two-variable polynomial X(y)Y(z)+Y(y)X(z) has coefficients on each diagonal nondecreasing toward the center. The same property for H(y)H(z) follows from log-concavity of H.

This property is preserved by products of symmetric polynomials with the property: each is a nonnegative sum of (yz)ʲ hₜ, where hₜ=Σᵢ₌₀ᵗ yⁱzᵗ⁻ⁱ. The identity hₜhₛ=Σᵢ₌₀^min(t,s)(yz)ⁱhₛ₊ₜ₋₂ᵢ proves closure. In Qₕ(y)Qₕ(z), a repeated index j has only products of log-concave factors by assertion 1. For a pair of distinct indices the common product Uₘ/(H₁H₂) has log-concave factors; the remaining symmetric pair is exactly the X,Y comparison. Addition with nonnegative weights αᵢαⱼ proves the property for Qₕ(y)Qₕ(z). Looking at the three central coefficients on each even diagonal gives the desired inequalities. The product formula handles the endpoint variant.

## Exact certificate for the local assertions

The polynomials in each comparison are multi-affine in the parameters λ₁,λ₂ and are convex combinations of their values at the corners 0 and 4. The verifier proves the stronger adjacent comparisons with *independently chosen* corners in the two factors. Taking products of their nonnegative interpolation weights proves the continuous statements.

At fixed leaf count write fₖ,gₖ for two such corner sequences. For a<32 all ranks are checked directly. For 1≤k≤100, the two margins are polynomials in a of degree at most 2k. Indeed every term of a local factor has the form w yʲ(1+y)^(ua+v), giving a coefficient w binom(ua+v,k−j), a polynomial of degree at most k (identically zero for k<j). The verifier computes all forward differences through order 2k at a=32 and checks their nonnegativity. Newton's formula at 32 expresses every larger integer value as a nonnegative binomial combination of these differences. This yields 7,000 univariate certificates.

For completeness the remaining infinite region has a direct bound. For a≥32 each corner polynomial in the list has a leading binomial (1+y)ᴹ with coefficient one; the two sequences being compared have the same M. In every other term w yʲ(1+y)^(M−e) one has e≥a, 1≤j≤5 and M≤5a+4, by expansion of H,E,X,Y above. The sum of the term weights is at most 144: each H has total weight at most 8 in this term representation, each R at most 2, B has weight 2 and J has weight 1. Here the term weight ignores the binomial factor itself.

At rank k≥100, relative to binom(M,k), each shifted binomial counts k-subsets containing j prescribed elements and avoiding e−j further elements. Conditional on the prescribed inclusions the probability of avoidance is at most ((M−e)/(M−j))^(k−j), by sequential sampling without replacement. For k≤M, the ratio is at most 6/7 because (e−j)/(M−j)≥(a−5)/(5a+4)≥1/7. Thus every local sequence lies between binom(M,k) and (1+1/(6(k+1)))binom(M,k) there. Indeed 864·101·6⁹⁵<7⁹⁵ and (k+1)(6/7)^(k−5) decreases thereafter.

For k≥101 the product of the two relative upper factors at k−1,k+1 is less than (k+1)/k, while the binomial ratio binom(M,k)²/(binom(M,k−1)binom(M,k+1)) is at least (k+1)/k. This proves the remaining comparisons; all terms vanish above M. Run `python3 -B uniform_gaps.py` for the finite part.

The same command checks the starting determinant expression against a separate rooted-tree recurrence on 156 examples, including both endpoint conventions. It compares every coefficient by packing the counts in a radix greater than the number of vertex subsets.
