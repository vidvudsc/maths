# Strict log-concavity for all sufficiently large caterpillars

**Theorem (proposed proof).** There is a universal N such that, for every caterpillar on n≥N vertices, the numbers dₖ of dominating sets of size k satisfy dₖ²>dₖ₋₁dₖ₊₁ at every interior rank of the positive support. No upper bound on a bare run, on the number of supports or on any leaf count is assumed. This establishes finiteness of possible exceptions to the conjecture in Remark 3.4. It does not identify N or exclude every finite exception. [Original question](https://arxiv.org/html/2605.02193v1)

Use the nonleaf spine, A pendant leaves, h supports, intervening bare runs rⱼ, and minimum size γ=h+Σ⌊rⱼ/3⌋. The one- and two-vertex trees are direct. We use the exact [support transfer](bounded-gaps.md#two-exact-transfer-formulas), the [fixed minimum-layer estimate](minimum-layers.md), and the [uniform single-run estimates](long-runs.md).

## Factor estimates on the entire caterpillar

First take selected tilt 0<x≤x₀, where x₀≤1 is the small constant from the run estimates. Under this probability a dominating set of size k has weight proportional to xᵏ. Let S=K−γ be its excess, where K is its size, and put

    L = Ax + Σⱼ b(rⱼ,x),
    b(r,x)=min((r+1)³x, (r+1)x^(1/3)).

For a uniform disk |u|<η the change in log Z from x to xeᵘ is O(L|u|), where Z=x^(−γ)D(x). To check the constants for arbitrarily many supports, write z for the ratio of absent to present prefix weights and q=log(1+z). The contraction in q is at most 1/2 at real parameters and at most 3/4 in the complex neighborhood of their compact real box established in the support transfer. For the ith site, w=x^(aᵢ−1)/(1+x)^(aᵢ) changes by O(x|u|) uniformly in aᵢ (use its uniform derivative on a small absolute x disk). Its incoming pair of gap ratios changes by O(min(1,bᵢ)|u|). Thus Δᵢ=|qᵢ(xeᵘ)−qᵢ(x)| satisfies

    Δᵢ ≤ (3/4)Δᵢ₋₁ + C[x+min(1,bᵢ)]|u|,

omitting the gap at the first support. In particular taking |u| sufficiently small keeps every step within the common analytic neighborhood, and ΣΔᵢ≤C L|u| since h≤A. In the logarithm of the product formula, the changes in all log(1+αz) terms and the final log(1+z) are bounded by this same sum plus the sum of the ratio changes. The run factors themselves contribute O(Σbᵢ |u|), and the leaf factors contribute O(Ax|u|). This proves the claim, including a consistent analytic determination of the normalized logarithm equal to zero at u=0. Cauchy's estimate gives E S≤CL, Var S≤CL, and a cubic Taylor remainder O(L|u|³) after the quadratic term on a smaller disk.

Write sθ=sin²(θ/2). The global characteristic modulus is at most exp(−c L sθ). To see this, condition on support statuses. The bare runs are independent of each other and of choices among leaves. For r≥R₀ their conditional moduli multiply to at most exp(−cΣbᵢ sθ), with the sum over those runs. Shorter runs contribute O(Ax) to L because h≤A. A selected support has independent leaves with one-leaf modulus Q=|1+xeⁱᶿ|/(1+x)≤exp(−c x sθ). The odds of a support being absent conditional on all other statuses are at most wᵢ: the change to selected can only increase the two incident run weights. The same bound conditional on earlier statuses follows by taking conditional expectations of the probability bound. Integrating the factors Q^(aᵢ 1_{i selected}) in reverse order gives an upper bound ∏(Q^(aᵢ)+wᵢ)/(1+wᵢ). Each factor is at most exp(−c'aᵢ x sθ). Indeed wᵢ≤1 and also wᵢ≤(1+x)^(−aᵢ)≤exp(−c aᵢx). For v=aᵢx sθ bounded use 1−(1−exp(−cv))/2; for large v absorb the prefactor in 2 exp(−cv). This proves the global bound.

For x≥x₀ use omission tilt y=1/x≤Y=1/x₀, integer variable J=n−K, and L=ny. The change in the log omission polynomial is O(L|u|) on a fixed disk about yeᵘ in log coordinates. The run estimates give changes O((r+1)y|u|) for the ++ logs and O(y|u|) for endpoint ratios. The support ratio is y/(1+y)^(aᵢ); as shown in the [upper-rank calculation](bounded-gaps.md#interior-and-upper-ranks), its change is O_Y(y|u|) uniformly in aᵢ. The same contraction and sum over sites applies, using A+h+Σrᵢ=n. Hence Var J≤CL and the cubic remainder is O(L|u|³). Also E J≤ny since selecting an omitted vertex gives an injection and its omission odds are at most y.

In omission coordinates the long-run factors give circle damping exp(−c Σ_{rᵢ≥30} rᵢy sθ). Conditional leaf factors give exp(−c A y sθ) by the same argument, using wᵢ≤1 and wᵢ≤Y exp(−c_Y aᵢy). Shorter runs contain O(A) vertices in total. The resulting bound is exp(−c L sθ) over the entire circle.

## Integer ranks

Every interior k has a unique tilt with mean selected size k, by strict positivity of the variance and the continuous range of the tilted mean from γ to n. In the small-selected-tilt regime, if k−γ→∞ then L→∞ by the bound on E S. In the omission regime n−k→∞ likewise gives L→∞. In either case center the corresponding integer random variable at its mean j. Its characteristic function on |θ|≤L^(−2/5) has the form

    exp(−Var θ²/2 + O(L|θ|³)).

The real part is nonnegative on this interval for large L and is bounded below by a positive constant for |θ|≤L^(−1/2). Fourier inversion of the second difference 2pⱼ−pⱼ₋₁−pⱼ₊₁ weights this real part by 2(1−cos θ). The inner contribution is at least c L^(−3/2); the region outside |θ|≤L^(−2/5) contributes in absolute value O(exp(−c L^(1/5))) by the global bound. Thus pⱼ²>pⱼ₋₁pⱼ₊₁, and untwisting the tilt gives the same strict inequality for the graph counts.

Suppose violations occurred on caterpillars of unbounded order. Take a subsequence in one of the two tilt regimes. An unbounded distance to the corresponding end has a further subsequence tending to infinity, just treated. At a fixed positive distance s from γ, the minimum-layer theorem instead bounds the limiting upper adjacent ratio by s/(s+1)<1. At fixed positive distance j from n the same upper ratio tends to j/(j+1): of all j-subsets of omissions a proportion at most j(j−1)/(n−1) contains a closed neighborhood, by the union bound over n neighborhoods of size at least two. These alternatives exhaust subsequences and prove the theorem.

## Exhaustion of small orders

Cut each edge joining two supports. Both endpoints are always dominated within their own stars, so the cut preserves every dominating set. The polynomial becomes a product over components. The inclusion of a star or a double broom in this enumeration is intentional. Each component has an ordered encoding of positive leaf counts with at least one bare site between successive supports. A component of order n is either a star or is formed from a shorter component by appending r≥1 bare vertices and a support with a≥1 leaves, increasing the order by r+1+a. Reversal can yield a second encoding of the same graph.

The program `finite_orders.cpp` enumerates every such encoding up to a requested order and checks its counts directly, using the ordinary three-state tree recurrence. Counts and products are exact within its allowed range n≤60. At each order it checks its traversal count against the separate counting recurrence just described. It also checks the sum of all enumerated polynomials at x=131 modulo 2⁶⁴ at each order against an independent aggregation using the rational run generating function. All 192,809,420 ordered components of orders 2 through 36 passed, with strict inequalities at every positive interior rank. Thus every caterpillar through order 36 satisfies the conjecture: convolution of interval-supported log-concave factors is log-concave, by the order-two Toeplitz minors and Cauchy–Binet. This finite computation does not close the gap to the universal but unknown N.

Compile with a C++17 compiler supporting unsigned 128-bit integers (GCC or Clang), choose an output path outside the source folder, and run the executable with argument `36`. Run `python3 -B long_runs.py` for the separate exact rational-formula and fixed-cut checks.
