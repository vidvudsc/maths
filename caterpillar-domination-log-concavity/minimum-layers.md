# Fixed layers above the minimum for unrestricted caterpillars

**Proposition (proposed proof).** Put γ=γ(T), the minimum dominating-set size. For every fixed s≥1, along any sequence of caterpillars whose orders tend to infinity,

    limsup d_(γ+s−1) d_(γ+s+1) / d_(γ+s)² ≤ s/(s+1).

In particular, a sequence of counterexamples of increasing order cannot have a log-concavity failure at bounded distance from its minimum size. Both the number and sizes of leaf clusters and the lengths between them may grow. The argument gives no explicit order cutoff.

Use the support weights, gap factors K and two-state transfer in the [bounded-gap proof](bounded-gaps.md#two-exact-transfer-formulas), in selected-size coordinates after removing x^γ. Write m=⌊r/3⌋ for a run of length r, δ=2−(r mod 3), v=(1+m)³. Put W=A+Σⱼ vⱼ where A is the total number of pendant leaves in this representation. W tends to infinity with order and h≤A≤W.

## The contribution of one long run

For endpoints in states p,q (1 for selected), let e=2−p−q. Suppose k=m+u≥1 bare vertices are selected. Place virtual endpoints at 0 and r+1, moving each outward one position if its support is absent. The k+1 gaps are positive, at most three, and the first and last have minimum length 1 or 2 according as their endpoint was selected or absent. These conditions are equivalent to dominating all the bare sites. Consequently the number of choices is the coefficient at degree

    D=3u+δ−e

of (1+t+t²)^(k−1) (1+t+⋯+t^(1+p)) (1+t+⋯+t^(1+q)), by taking the deficits of the gap lengths from three. A negative degree gives zero. Runs with m=0 have only finitely many possibilities and are handled directly from the word definition of K.

For u fixed, e=0 and m→∞ at fixed residue, the coefficient equals m^(3u+δ)/(3u+δ)! + O_u((1+m)^(3u+δ−1)); at degree zero it equals one exactly. The leading term picks one deficit at each of D distinct internal positions. In particular K₊₊(0) is bounded above and below by absolute positive multiples of (1+m)^δ. Uniformly in all feasible u, the coefficient at D≥0 is at most binom(k+D,D)≤[C(1+m)]^D/D!, since k≤r. Therefore the coefficient of xᵘ in Kₚq(x)/K₊₊(0) is bounded by

    C (1+m)^(−e) (C' v)^u

with absolute constants. This gives a disk |x|≤c/v on which κ(x)=K₊₊(x)/K₊₊(0) stays close to one, and the ratios α=K₊₋/K₊₊ and β=K₋₋/K₊₊ are O(1/(1+m)). On a smaller disk, Cauchy's formula bounds their first and second derivatives by O(v/(1+m)) and O(v²/(1+m)), respectively. Derivatives of log κ of orders one and two have bounds O(v) and O(v²).

## The effect of changing support statuses

Let Z(x)=x^(−γ)D(x), extending at zero. Factor the partition sum as

    Z(x)=(1+x)^A (∏ K₊₊,ⱼ(x)) G(x).

In the notation of the transfer, log G=Σ log(1+αⱼ zⱼ)+qₕ, with qᵢ=log(1+zᵢ). On a fixed sufficiently small disk in the scaled variable t=Wx, the normalized log G(t/W) has second derivative o(1) uniformly over these caterpillars as W→∞. The following details give the estimate.

Put τⱼ=vⱼ/W. At a site, wᵢ=x^(aᵢ−1)/(1+x)^(aᵢ) has uniformly bounded first and second derivatives in x on a fixed small disk, by the geometric bound for aᵢ≥2. In t coordinates its bounds are O(W⁻¹), O(W⁻²). For the incoming gap the bounds on α and β derivatives become O(τⱼ/(1+mⱼ)) and O(τⱼ²/(1+mⱼ)). The real transfer at t=0 contracts q by a factor at most 1/2. On the small scaled disk the parameters stay close to their real values at zero. The same compact-neighborhood argument as in the bounded-gap proof keeps all qᵢ within the analytic neighborhood and bounds the q derivative of the transition by 3/4. Its other first and second partial derivatives are uniformly bounded there.

For a transition put dᵢ=W⁻¹+τⱼ/(1+mⱼ) and eᵢ=W⁻²+τⱼ²/(1+mⱼ), omitting the gap terms at the first site. Differentiating the recursion in t gives

    |qᵢ'| ≤ (3/4)|qᵢ₋₁'|+C dᵢ,
    |qᵢ''| ≤ (3/4)|qᵢ₋₁''|+C(|qᵢ₋₁'|²+dᵢ²+eᵢ).

The initial q₁=log(1+w₁) obeys the bounds with preceding values zero. The first inequality and Cauchy–Schwarz with geometric weights give Σ|qᵢ'|²≤CΣdᵢ². Summing the second gives Σ|qᵢ''|≤CΣ(dᵢ²+eᵢ). The same upper bound applies to |(log G)''| by differentiating its displayed sum. It tends to zero: h/W²≤1/W, and Σ τⱼ²/(1+mⱼ) tends to zero. Indeed for mⱼ≤M that sum is bounded by (1+M)³/W using Στⱼ≤1, and the remaining sum is at most 1/(1+M). This proves the estimate. The first-derivative inequality also gives |(log G)'|=O(Σdᵢ)=O(1) on the scaled disk.

## Subsequence limits of the normalized counts

Let μ=Z'(0)/Z(0)=d_(γ+1)/d_γ. The uniform estimates give μ/W≤C. We also need μ/W≥c>0. Adding a leaf at a selected support, as in the bounded-gap proof, gives μ≥A/2. For a minimum set the support string has weights wᵢ(0) and gap factors Kₚq(0). Conditional on the exterior of a given gap, the three assignments other than ++ to its endpoints have weights no greater than the ++ weight: choosing a support weakly improves the adjacent gap factors and its site weight. Moreover, for a long gap each of those three weights is at most O(1/(1+m)) times the ++ weight by the run estimate. Conditional probabilities need only be considered on feasible exteriors. Hence the probability Pⱼ of ++ is at least 1/4 and tends uniformly to one for mⱼ→∞.

Keeping everything else at minimum and using exactly one extra bare vertex in gap j contributes Pⱼ κⱼ'(0) to μ. This follows by taking the coefficient ratio for that gap with both endpoints selected. The events for different gaps and the single extra leaf extensions are disjoint, since their excess is in different places. For large m, κ'(0)/v approaches δ!/(3+δ)!, uniformly over the three residues. Gaps with bounded m contribute only O(A) to W. This proves the lower bound and, for any set of gaps, μ≥Σ Pⱼ κⱼ'(0) over that set.

Order the gaps by decreasing τ. Pass to a subsequence along which μ/W→b and each ordered τⱼ→λⱼ, padding by zeros, and take constant residues for every λⱼ>0 by diagonal extraction. Then Σλⱼ≤1. For each positive λⱼ the corresponding mⱼ tends to infinity and the normalized gap factor κⱼ(t/W) tends on a fixed small disk to

    Ψδ(λⱼ t),       Ψδ(z)=Σᵤ≥₀ δ! zᵘ/(3u+δ)! .

This follows coefficientwise from the one-run calculation and uniformly on smaller disks by the geometric coefficient bound. For the tail past the largest J gaps, the error in replacing the sum of log κ by its linear term is O(|t|² times the sum of τⱼ² for j>J), at most O(|t|²/(J+1)). The log of the normalized support factor has vanishing nonlinear part by the preceding section, and the same is true for A log(1+t/W). Thus Z(t/W)/Z(0) tends locally uniformly to

    exp(θt) ∏_{j: λⱼ>0} Ψδⱼ(λⱼt),
    θ=b−Σ Ψδⱼ'(0)λⱼ ≥0.

For the sign, use μ≥Σ Pⱼ κⱼ'(0) on the first J positive-limit gaps and then let J increase. The product converges on the small disk since Σλⱼ≤1. Its linear coefficient including the exponential is b≥c, so all coefficients of the limit are positive.

## Coefficient inequality in the limit

Each nonconstant factor has positive coefficients aₖ with (k+1)aₖ₊₁/aₖ nonincreasing. For Ψδ this follows because one of 3k+δ+1, 3k+δ+2, 3k+δ+3 equals 3(k+1), canceling the numerator up to the factor 1/3. For the exponential the ratio is constant.

For completeness this property passes to convolution. For two such positive sequences a,b, let c be their convolution and choose I,J conditional on I+J=k with mass proportional to aᵢbⱼ. Both I and J stochastically increase as k increases: for I the new-to-old weight ratio on the old support is proportional to bₖ₊₁₋ᵢ/bₖ₋ᵢ, which is nondecreasing in i by log-concavity; an additional possible I=k+1 is largest. Equivalently sum the ordered weight cross-products across each threshold. Symmetry gives the assertion for J. Then (k+1)cₖ₊₁/cₖ is the conditional expectation of the sum of (I+1)aᵢ₊₁/aᵢ and (J+1)bⱼ₊₁/bⱼ, by reindexing the two sums. Both terms have nonincreasing expectations. Constant factors may be omitted. Finite products therefore have this property and the resulting cross-product inequalities pass coefficientwise to the infinite product.

The coefficients of our converging series are d_(γ+s)/(d_γ Wˢ). The inequality in its positive limit gives the claimed upper bound s/(s+1) on the adjacent ratio. Every initial subsequence has a further subsequence of the stated form, which proves the limsup assertion for arbitrary growing caterpillars.
