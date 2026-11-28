# The first interior rank at every finite order

Let γ be the minimum size of a dominating set of a caterpillar, and let dₖ count its size-k dominating sets. Then

    d_(γ+1)² > d_γ d_(γ+2)  whenever γ+2 ≤ |V|.

The proof allows arbitrary leaf multiplicities and lengths of bare stretches.

## Local rank counts

Use a spine whose first and last sites each have a leaf. Every caterpillar on at least three vertices has such a spine, possibly consisting of a single site. The one- and two-vertex cases have no interior index of the indicated form. In spatial order the features alternate between supports and bare stretches. Write a ≥ 1 for the number of leaves on a support and r ≥ 0 for the length of a stretch. Assign each support a status + (selected) or − (omitted). With fixed statuses the generating polynomial factors. After removing one mandatory selection per support the local factors are

    f(+) = (1+x)^a,    f(−) = x^(a−1).

After removing m = floor(r/3) selections per stretch its factor is x^(−m) Fₚq, where Fₚq counts selections dominating the r bare sites given the neighboring statuses p and q. With both neighbors selected, m selections suffice, and with any statuses fewer cannot suffice. Hence γ equals the number of supports plus the sum of the m. All factors have nonnegative coefficients, and every fixed coefficient is nondecreasing when an endpoint status changes from − to +. For a support this follows from binom(a,a−1) ≥ 1, and for a stretch from inclusion.

For a vector t of local excess ranks let W(t) be the sum over all statuses of the product of the corresponding local coefficients. The global coefficient d_(γ+s) is the sum of W(t) over vectors of total s.

## Increasing one rank

Hold the ranks of all features except i fixed. For a support, the polynomial obtained by varying its rank has the form C((1+x)^a + θ x^(a−1)) where C ≥ 0 and 0 ≤ θ ≤ 1. Indeed the remaining factors at status − contribute at most their contribution at +, term by term. If C=0 all coefficients vanish. For a≥3 the only binomial inequality that could weaken is the one centered at a−2 (and, with zero extension, the index a is automatic). It holds strictly because

    binom(a,2)² − (a+1) binom(a,3) = a(a−1)(a²−a+4)/12 > 0.

For a=1,2 the sequences are (1+θ,1) and (1,2+θ,1). In particular the inequality centered at rank one is strict for every a when C>0, using zero extension.

For a stretch, the rest of the chain splits into disjoint left and right pieces. Its varying polynomial therefore has the form x^(−m) Σₚq cₚ Fₚq bq, with nonnegative endpoint weights. The [bare-stretch kernel theorem](rank-kernel.md) implies log-concavity for all such weights. In detail, multiply that kernel on the left by the matrix with entries δᵢₜ cₚ at (i,(t,p)) and on the right by the matrix with entries δₜⱼ bq at ((t,q),j). These two matrices have nonnegative ordered minors of size two, because each rank block has disjoint support from the next. Cauchy–Binet gives nonnegative ordered minors in the resulting scalar Toeplitz matrix. Taking consecutive ranks and shifting by m proves the assertion.

Thus for every nonnegative vector t and coordinate vector eᵢ,

    W(t) W(t+2eᵢ) ≤ W(t+eᵢ)².                                   (1)

## Increasing two different ranks

For distinct features i<j choose a support separating them, allowing the separating support to be one of those features. The two pieces share its status only. Assign its local site factor to exactly one piece, keeping i on the left and j on the right. For u,v in {0,1}, let Lᵤ and Rᵥ be the two partial sums conditional on that status when the marked local ranks increase by u and v. Each is a two-entry vector with its + entry at least its − entry. This follows by fixing every other status and using the coefficientwise inequalities above. Write Zᵤᵥ = Lᵤ·Rᵥ, so Zᵤᵥ = W(t+ueᵢ+veⱼ).

If any of the four + entries is zero its entire vector vanishes and the desired product inequality holds. Otherwise let ℓᵤ and bᵥ be the ratios of the − to the + entries. They belong to [0,1], so

    Z₀₀ Z₁₁ / (Z₁₀ Z₀₁)
      = 1 + (ℓ₀−ℓ₁)(b₀−b₁) / ((1+ℓ₁b₀)(1+ℓ₀b₁))
      ≤ 2.                                                        (2)

## Summing the inequalities

Take t=0. Each way to add two selections either puts both increments at one feature or puts one at each of two different features. Summing (1) and (2) gives

    d_γ d_(γ+2) ≤ Σᵢ W(eᵢ)² + 2 Σᵢ<ⱼ W(eᵢ)W(eⱼ) = d_(γ+1)².

The one-coordinate comparison is strict at every support because the all-selected support assignment admits the minimum rank on every other feature, hence C>0. This proves the strict inequality.

More generally, fix any vector t of lower bounds on the local excess ranks, and nonnegative real weights λᵢ. Set cₛ = Σ W(t+u) ∏ λᵢ^uᵢ over u≥0 of total s. The same proof gives c₁² ≥ c₀c₂, by multiplying (1) by λᵢ² and (2) by λᵢλⱼ. The first interior inequality of each such constrained count follows. Higher global ranks involve overlapping choices of the lower bounds, and require an additional argument.

The accompanying verifier enumerates dominating vertex subsets directly and records the rank contributed by each feature. It checks both local comparisons on all occupied rank vectors in its finite test families.
