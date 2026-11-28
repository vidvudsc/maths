# Strict log-concavity for sufficiently large caterpillars with bounded gaps

**Theorem (proposed proof).** For each fixed integer R≥0 there exists N(R) such that every caterpillar of order n≥N(R) with at most R consecutive bare sites between supports has strictly log-concave domination counts on the interior of their positive support. The number of supports, the leaf count at each support, and the order in which they occur are unrestricted. The argument does not give a numerical cutoff checked against all smaller trees. [Original question, Remark 3.4](https://arxiv.org/html/2605.02193v1)

Use the nonleaf vertices as the spine. Its endpoints have leaf neighbors. Let h be the number of supports, aᵢ≥1 their leaf counts, A=Σaᵢ, and rⱼ the h−1 intervening bare-run lengths, including zero. Then A≤n≤(R+2)A. Stars correspond to h=1. Write dₖ for the number of dominating sets of size k and γ for the smallest such size.

## Two exact transfer formulas

Use + for a selected support and − for an omitted support. A selected support permits any choice of its leaves. An omitted support forces every one of its leaves to be selected, and is then dominated. The remaining conditions concern only the bare runs and separate given the support statuses.

For a run of length r and endpoint choices p,q, count binary words of length r which, augmented by p and q, have a selected site in each bare site's three-site closed neighborhood. In the selected-size formula let Kₚq(x) weight each word by x to the number selected minus m=⌊r/3⌋. All exponents are nonnegative. Even with both endpoints selected the middle r−2 sites require at least ⌈(r−2)/3⌉=m selected sites for r≥2. Conversely m suffice: with r=3m+d, 0≤d≤2, place the m selected sites so that all m+1 edge gaps between the selected endpoints have lengths ≤3, possible since r+1≤3(m+1) and r+1≥m+1. The cases r=0,1 also give m=0. Thus K₊₊(0)>0, and γ=h+Σ⌊rⱼ/3⌋ by taking every support and no leaves. Each support group costs at least one selected vertex. The polynomial for excess above γ has support-site weights

    sᵢ(x)=(1+x)^(aᵢ),     uᵢ(x)=x^(aᵢ−1)

for + and − respectively. Its sum over all support strings of the products of site and run weights is x^(−γ)D(x), where D(x)=Σdₖxᵏ.

For omission counts, let Kₚq(y) instead weight each valid word by y to the number omitted. The corresponding site weights are sᵢ(y)=(1+y)^(aᵢ) and uᵢ(y)=y. This partition sum is yⁿD(1/y). For either choice of weights at a nonnegative real argument, K₋₊=K₊₋ by reversal and K₋₋≤K₊₋≤K₊₊ by inclusion. The inequalities also hold coefficient by coefficient.

Let zᵢ be the ratio of the partial sums ending in − and + at site i, wᵢ=uᵢ/sᵢ, α=K₊₋/K₊₊ and β=K₋₋/K₊₊ for the current gap. Then z₁=w₁ and

    zᵢ₊₁ = wᵢ₊₁ (α+β zᵢ)/(1+α zᵢ).

The full sum is the product of all sᵢ, all K₊₊(1+α zᵢ) over the gaps, and the final 1+zₕ. In both coordinates 0≤w≤1 on the nonnegative real axis (at zero use the polynomial limits). Also 0≤β≤α≤1, so all real zᵢ lie in [0,1].

Put q=log(1+z). In this coordinate the absolute derivative of a transition is

    (1+z) w |β−α²| / [(1+αz)(1+αz+w(α+βz))] ≤ 1/2.

For β≥α² use β−α²≤α(1−α)≤1/4 and 1+z≤2. Otherwise use α(1+z)≤1+αz and wα/(1+wα)≤1/2. The denominators are bounded away from zero on the real parameter box. By compactness the maps on complex inputs near this box have analytic logarithms with derivative in q of modulus at most 3/4 in a common neighborhood. Only perturbations of admissible real triples (w,α,β) are needed. This contraction makes the estimates independent of the number of factors.

## Lowest ranks

For |x| small, each gap polynomial and ratio is analytic and differs from its value at zero by O_R(|x|), since there are just R+1 possible gap lengths and K₊₊(0)>0. The same estimate holds uniformly for wᵢ(x). For one leaf w=(1+x)⁻¹. For at least two, |w|≤|x| |1+x|⁻² (|x|/|1+x|)^(aᵢ−2). Starting at z₁, the contraction gives |qᵢ(x)−qᵢ(0)|≤C_R|x| for all i: the next error is at most 3/4 times its predecessor plus a uniform O_R(|x|). Choosing a small enough fixed disk keeps the induction inside the analytic neighborhood. Taking logarithms of the product formula, including the A log(1+x) term, now gives a uniform disk about zero on which

    log[x^(−γ) D(x)/d_γ] = Σⱼ≥₁ ℓⱼ xʲ,       |ℓⱼ| ≤ A C_Rʲ.

Indeed the normalized logarithm has magnitude O_R(A) on a fixed smaller circle, so the coefficient estimate follows by Cauchy's formula after increasing C_R.

Its first coefficient μ=d_(γ+1)/d_γ is at least A/2. In a minimum set each selected support has no selected leaf. For each fixed support at least half the minimum sets contain that support: if it is omitted it must have exactly one leaf (else swapping all its leaves for the support decreases size), and the swap is injective. Add one leaf at a selected support to a minimum set. From the result one can recover the added leaf uniquely as the only selected leaf with a selected support. Counting these distinct extensions gives the claimed lower bound.

Here is the coefficient argument converting the disk into a whole interval of strict log-concavity. Let cₛ=d_(γ+s)/d_γ, tₛ=cₛ₋₁/cₛ, and Tₛ=s/tₛ. Put tᵢ=0 for i≤0. Differentiating the exponential of the logarithm gives T₁=μ and

    Tₛ = μ + Σⱼ≥₂ jℓⱼ ∏ₗ₌₁^(j−1) tₛ₋ₗ.

There is δ>0 depending only on C_R with 0<tₛ₊₁−tₛ≤8/A whenever s+1≤δA. Here are details. Induct with Tᵢ≥A/4 and tᵢ≤v=4δ in the stated range. Also t₁≤2/A. For C_R v≤1/2 the correction to μ in Tₛ₊₁ is bounded by A Σⱼ≥₂ j C_Rʲ vʲ⁻¹, at most A/4 on shrinking δ. Telescoping the products at consecutive s yields |Tₛ₊₁−Tₛ|≤8Σⱼ≥₂ j(j−1)C_Rʲ vʲ⁻². This is bounded by a constant independent of sufficiently small δ. Choose δ so that v times this bound is ≤1/2. Then

    tₛ₊₁−tₛ = [1−tₛ(Tₛ₊₁−Tₛ)]/Tₛ₊₁

is positive and at most 6/A, closing the induction including its bound on tₛ₊₁=(s+1)/Tₛ₊₁. The counts exist through these ranks since selecting the whole spine shows n−γ≥A. Increasing tₛ gives strict log-concavity there.

## Interior and upper ranks

Choose a fixed x₀>0 so small that under the probability proportional to x₀ᵏ on dominating sets, the expected selected size is at most γ+δA/2. This follows from the logarithmic coefficient bound by evaluating Σ jℓⱼx₀ʲ. For any interior rank k≥γ+δA/2, the positive tilt with mean k then satisfies x≥x₀: the mean is continuous and strictly increasing in log x with derivative the variance, and ranges between γ and n. For large A the two ranges overlap. In omissions this tilt is y=1/x∈(0,Y], Y=1/x₀, with mean j=n−k.

Uniformly on this interval there are constants η,C>0 such that the centered logarithmic moment generating function is analytic for |u|<η and has Taylor remainder O(Ay|u|³) after its quadratic term on a smaller disk. To verify this let ζ=yeᵘ. The gap factors, ratios and their logarithms where used are regular near [0,Y]: K₊₊ is positive there, including at zero. Their changes from y are O_R,Y(y|u|). For |u| small, |1+ζ|≥1+c y with c>0. Hence w=ζ/(1+ζ)^(aᵢ) and its u derivative satisfy |w|≤C y exp(−c' aᵢy) and |∂ᵤw|≤C y(1+aᵢ y) exp(−c' aᵢy)≤C' y. This covers arbitrarily large leaf counts. The contraction and product formula as above now give |log D_omit(yeᵘ)−log D_omit(y)|≤C A y |u|. Cauchy's formula bounds all higher Taylor terms as claimed. In particular the omission variance is at most C A y.

The characteristic function also satisfies a bound over the entire circle. Conditional on the spine choices each leaf at a selected support is independently omitted with probability y/(1+y). Put q=|1+yeⁱᶿ|/(1+y)≤exp(−c y sin²(θ/2)) with c depending only on Y. Conditional on all other support statuses, the odds for support i to be omitted are at most wᵢ=y/(1+y)^(aᵢ), since switching that support to selected relaxes both adjacent bare-run conditions. The same odds bound holds when conditioning on earlier supports only. Exposing the supports successively therefore gives

    |E exp(iθJ)| ≤ E ∏ᵢ q^(aᵢ 1_{i selected})
                 ≤ ∏ᵢ (q^(aᵢ)+wᵢ)/(1+wᵢ)
                 ≤ exp(−c' A y sin²(θ/2)),

where J counts omissions. For the last bound put v=aᵢ y sin²(θ/2). Since wᵢ≤1, the individual factor is at most 1−(1−exp(−cv))/2. This gives exp(−c''v) on any bounded v interval. For large v use wᵢ≤Y exp(−aᵢy/(1+Y)) and absorb the constant prefactor in exponential decay. Also j≤ny≤(R+2)Ay: the map selecting an omitted vertex injects its configurations into those with it selected, bounding its omission odds by y.

Now consider any sequence of these tilted integer means with j→∞. Then L=Ay→∞. Let φ(θ)=E exp(iθ(J−j)) and pₗ=Pr(J=l). On |θ|≤L^(−2/5), log φ=−Var(J)θ²/2+O(L|θ|³), so its real part after exponentiation is nonnegative and is bounded below by a positive constant on |θ|≤L^(−1/2). Fourier inversion gives

    2pⱼ−pⱼ₋₁−pⱼ₊₁ = (1/2π) ∫₋π^π 2(1−cos θ) Re φ(θ) dθ.

The small interval contributes at least c L^(−3/2). Outside |θ|≤L^(−2/5) the circle bound makes the absolute contribution O(exp(−c L^(1/5))). This proves strict positivity for sufficiently large L. The arithmetic-mean inequality implies pⱼ²>pⱼ₋₁pⱼ₊₁. Removing the tilt preserves the log-concavity comparison.

Finally, if j≥1 is fixed as n grows, a uniformly chosen j-subset of omitted vertices is invalid only if it contains an entire closed neighborhood. All n closed neighborhoods contain at least two vertices. A union bound gives failure probability at most j(j−1)/(n−1). Thus dₙ₋ⱼ/binom(n,j)→1 at each fixed j, and the adjacent count ratio dₙ₋ⱼ₋₁dₙ₋ⱼ₊₁/dₙ₋ⱼ² tends to j/(j+1)<1.

Any sequence of alleged violations with n→∞ either lies in the proved lower interval or has a subsequence with j fixed or j→∞ in the tilted interval. Each possibility contradicts the corresponding strict inequality. This establishes the asserted existence of N(R).

## Why the earlier boundary comparison breaks down

Take two one-leaf supports separated by five bare sites and then append four bare sites after the second. Let B count selections by omissions that dominate this entire prefix and A count selections allowed if an additional selected neighbor is attached at the right. At omission ranks eight and nine, (B₈,B₉)=(19,1) and (A₈,A₉)=(42,2). Thus B₈A₉−B₉A₈=−4. This exact example rules out the proposed universal order B≼A on such prefixes. It concerns auxiliary boundary counts; the two transfer formulas above work directly on the domination polynomial.
