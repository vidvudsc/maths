# Five interior inequalities at the upper end, for arbitrary caterpillars

Let cᵢ=d_(n−i) count valid sets of i omitted vertices. We obtain strict log-concavity at every positive interior rank with i≤5. More generally, the argument supplies an explicit order bound for every i: if n≥3(i+1)², then cᵢ²>cᵢ₋₁cᵢ₊₁ at positive interior ranks.

The omission sets form a hereditary family. Its forbidden subsets are precisely the pairs consisting of a support and one of its leaves, and the triples consisting of each bare spine vertex and its two neighbors; containing any one of these forbids the omission set. This description uses an end-supported spine and holds for n≥3. A support's own domination condition is implied by its leaf constraints.

Fix t=i−1. Write F for the sum, over all valid t-sets, of the number of vertices outside the set whose addition makes it invalid. Counting extensions gives

    (t+1)c_(t+1) = (n−t)cₜ − F,
    (t+2)c_(t+2) ≤ (n−t−1)c_(t+1).

It therefore suffices that (t+2)F < (n+1)cₜ, by comparing the two successive ratios.

## An explicit bound at large orders

Let L be the number of leaves and B the number of bare sites. The forbidden list has L pairs and B triples, with L+B ≤ n. A fixed pair is contained in binom(n−2,t−2) of the unrestricted t-sets. The corresponding count for a triple is no larger. A pair can witness a failed extension in 2 binom(n−2,t−1) ways; a triple in 3 binom(n−3,t−2) ways. In the range n≥3(t+2)² the latter is at most the former (for t≥1 compare 3(t−1) with 2(n−2); for t=0 both vanish). Thus, writing out the binomial ratios,

    F / cₜ ≤ 2t(n−t) / (n−1−t(t−1)).

Here the denominator is positive, and n−1−t(t−1) > 2t(t+2). This proves the sufficient strict inequality throughout the claimed range.

## Exact smaller orders

Group the leaf pairs by their support. For a support with a leaves, let m=n−a−1. The number of unrestricted t-sets violating a pair at this support is exactly

    Eₐ = binom(n−1,t−1) − binom(m,t−1).

The number of failed extensions it can witness, counting each extension once within that support, is at most

    Uₐ = a binom(m,t−1) + binom(n−1,t) − binom(m,t).

The first term adds a leaf when its support is present in a valid omission set, so all its leaves are initially outside. The last two terms add the support when at least one of its leaves is already omitted. For a bare site put E* = binom(n−3,t−3), U* = 3 binom(n−3,t−2). Indices outside the binomial range have value zero.

Give each support group of size a+1 the cost (t+2)Uₐ+(n+1)Eₐ and each bare site of size one the analogous starred cost. If the sum of costs is strictly less than (n+1)binom(n,t), then the desired inequality holds, since F is bounded by the sum of the U terms and cₜ is at least binom(n,t) minus the sum of the E terms. To verify the comparison it suffices to maximize cost over *all* partitions of the n vertices into these block sizes. If wⱼ denotes the cost for size j, the maximum satisfies M(0)=0 and M(k)=max_{1≤j≤k}(M(k−j)+wⱼ), using the costs for ambient n throughout.

Run `python3 -B upper_layers.py`. It verifies the strict bound for every 0≤t≤4 and 37≤n<3(t+2)². In particular at n=37 and t=4 the maximum is 2,508,080 and the comparison value is 2,509,710. Orders through 36 are covered by the independent [complete coefficient enumeration](eventual-all.md). Together these arguments give the five stated inequalities for every order. The numeric cutoff is sufficient and can exceed the true onset.
