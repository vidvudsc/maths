# Two missing adjacencies

**First-stage reduction.** Suppose e misses two other vertices z,w. If both have degree at least two, the domination sequence is unimodal at every order. More generally any counterexample with these two exceptions must have order between 18 and 102 after deleting isolates. One of z,w must be a leaf and the other must have degree at most five. There are 212 parameter tuples left by the test; these are possibilities, not examples. If one of the exceptions is isolated, removing it reduces to the [one-exception case](one-exception.md).

The [pendant-vertex reduction](pendant-reduction.md) settles all the remaining tuples and gives the all-orders conclusion with two exceptions.

Write A=N[z] and B=N[w] in G−e, with sizes a≤b, intersection size c and union size u=a+b−c. Assume a≥2 after removing isolates, and first take n≥18. Use the same two-addition experiment with m=n−1. At a pivot k≥ceil(n/2)+1 the (k−1)-set has more than two sites, so even when it omits e it already dominates e. Let P(r) be the miss probability of an r-clause on a uniform (k−1)-set of m ordinary sites, and Q(r) the analogous probability at k−2.

If the base omits e, the ordinary positive pairs admit the previous shortest-clause bound T, retaining the known contributions of A and B in the sum over the m indexed closed neighborhoods. This works also if A and B coincide. Pairs using e must hit each still-missed exceptional clause with their ordinary site. Their expected count is at most 2aP(a)+2bP(b). If the base includes e, a positive pair requires both A and B missed. One new site must lie in A outside B and the other in B outside A. Thus the conditional expected positive count equals 2(a−c)(b−c)Q(u).

The ratio of the base-includes-e probability to the base-omits-e probability is (k−1)/(n−k+1). A k-set containing e succeeds with conditional probability 1−P(a)−P(b)+P(u). The binomial curvature argument therefore suffices if

    2w₀² + (m−2) max_r (r²−w₀²)_+ P(r)
       + [(a²−w₀²)_+ + 2a]P(a) + [(b²−w₀²)_+ + 2b]P(b)
       + 2(a−c)(b−c)(k−1)Q(u)/(n−k+1)
       ≤ (n+1)[1−P(a)−P(b)+P(u)].

It suffices to check the first pivot. The right side is a hitting probability times a constant and increases with k. All the left-side terms decrease with k. For the last term the rank-dependent factor is (k−1)[(n−k) falling (u−1)]/[(n−1) falling u]. The ratio at the next rank is at most one since ku≥n, taking zero beyond the support.

For n≥193 take w₀=4. The ordinary-pair bound is at most 32+(n−1)5/16 as in the one-exception proof. The terms 2aP(a)+2bP(b) are at most 2. At the first pivot Q(u)≤(51/100)^u, the ratio (k−1)/(n−k+1) is at most 2, and (a−c)(b−c)≤u²/4. Thus the additional term is at most u²(51/100)^u≤2. The right side is at least (n+1)/2 since a,b≥2. These bounds prove the inequality at every such order.

For 18≤n≤192 the [exact verifier](two_exceptions.py) uses the common denominator binom(m,k−1). Multiplying (k−1)Q(u)/(n−k+1) by this denominator gives exactly binom(m−u,k−2). It tests every possible a,b,c, allowing even triples that might not arise in a graph. The upper-region test succeeds except at the 212 tuples described above. Smaller orders are covered by the [finite graph certificate](../interval-graph-domination-unimodality/finite-orders.md).
