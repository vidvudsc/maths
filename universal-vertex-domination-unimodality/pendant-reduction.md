# Completing the two-exception case

**Proposed theorem.** Every finite simple graph of order n with maximum degree at least n−3 has a unimodal domination sequence. This extends the universal-vertex result to a vertex missing as many as two other vertices. The [first-stage certificate](two-exceptions.md) leaves 212 tuples with 18≤n≤102. We finish them here.

Use the notation of the first stage. Vertex z is a leaf with support y, so A={z,y}. If A⊆B, hitting A suffices whenever e is chosen. The single-exception proof applies verbatim from the first required pivot, since any ordinary base already dominates e at these sizes. This covers the four tuples with c=2. Otherwise w is distinct from y and nonadjacent to z (if w=y it contains both z and itself in B). We have c=1 exactly when y meets w.

## Splitting on the support

Remove z and y, leaving m=n−2 vertices. Write U for the generating polynomial of dominating sets of the induced graph on those m sites. When y is omitted, z is forced and the remaining sites must dominate that induced graph. Write V for the selections on the m sites that cover all requirements left by selecting y. In that case z is optional and all requirements it could satisfy are already met by y. The finite families counted by U and V are upward-closed and U is contained in V. The original polynomial is exactly x R(x), with

    R(x)=U(x)+(1+x)V(x).

Selecting e in the U family covers all requirements except hitting the closed neighborhood of w in the induced graph, of size b−c. In the V family there is no remaining requirement after selecting e if c=1, while for c=0 the same size-b clause must be hit. When e is omitted, each family has at most m−1 ordinary clauses relevant in the ranks at issue. For U there may also be the requirement to dominate e itself, automatically met by any ordinary set with at least two sites. For V this requirement is covered by y. Adjoining a dummy site to V represents the factor (1+x) and leaves all these clauses unchanged. Even with that dummy present, every base at the ranks tested has enough original ordinary sites for the preceding observation.

Let N=m+1. Write u_k for the U fraction at rank k on m sites, and v_k for the fraction of the dummy-augmented V family on N sites. The fraction of R relative to the N-site binomial row is

    F_k=v_k+(N−k)u_k/N.

Both u and v are nondecreasing. Counting just the dummy-absent sets in V gives v_k≥(N−k)u_k/N. It follows that F_(k−1)≤F_k+u_k/N≤[1+1/(2(N−k))]F_k.

For either family on q sites let D denote a nonnegative upper bound on q(q−k) times the centered second difference of its normalized fractions and let H be a lower bound on its success probability conditional on including e at rank k. Use exactly the one-exception bounds, with the actual clause cap m−1. When no exceptional clause is required H=1 and we use the universal-vertex bound. Otherwise H=1−P(a) where a is the remaining size and P is the miss probability for q sites. In both cases these bounds hold at each individual pivot tested directly, including central ranks. The rank restriction in the earlier proof served only to establish its final numerical bound.

Denote the resulting pairs by D_V,H_V and D_U,H_U. Differencing the term (N−k)u_k/N twice gives [(N−k−1)Δ²u_k−2(u_k−u_(k−1))]/N, where Δ² denotes the centered second difference. Since m=N−1, this yields

    N(N−k)Δ²F_k ≤ D_V + [(N−k)/m]D_U.
    NF_k/k ≥ H_V + [(N−k)/m]H_U.

The second inequality counts successful selections containing e in each summand. The squared first-difference identity from the main proof, now using the displayed bound on F_(k−1)/F_k, gives ordinary log-concavity of R at k whenever

    [1+1/(2(N−k))][D_V+(N−k)D_U/m] ≤ (N+1)[H_V+(N−k)H_U/m].

The [exact rational verifier](pendant_reduction.py) checks this at every required pivot in the 208 nonnested tuples, with one type of initial pivot handled next. It sizes each binomial explicitly for the corresponding ground set and takes the best of ten permissible thresholds. The 2,314 rational comparisons all pass.

## Two disjoint leaf edges at the first even pivot

In an even-order graph n=2h in this residual range, suppose b=2 and c=0. Both z and w are leaves, with distinct supports y and y′. The original sequence is weakly increasing from h to h+1. This allows us to start the log-concavity check one pivot later.

Take a uniform dominating (h+1)-set S. Conditional on y selected, z is a dummy: all requirements it can cover are already covered. Its inclusion probability is at most h/(2h−1). Indeed among the remaining 2h−1 sites the dummy has smallest inclusion probability. Swapping a selected dummy for any unselected site is an injection into the opposite event, since success is upward-closed in the other sites and independent of the dummy. The average marginal is h/(2h−1). The same reasoning applies to w given y′.

Exactly one choice on a leaf edge makes that choice essential. The edges are disjoint. Put v=Pr(y omitted)+Pr(y′ omitted) in the uniform dominating layer. Then the mean number of essential sites is at least

    2 − [h/(2h−1)](2−v).

Any set containing e,z,w dominates. The unconditional fraction of (h+1)-sets containing these three and omitting a particular support is a lower bound for the conditional probability that the support is omitted among dominating sets. Hence

    v ≥ (h+1)(h−1)/[2(2h−1)(2h−3)] ≥ 1/8 ≥ 1/h

because h≥9 here. Substitution gives mean at least one. Counting successful single deletions gives d_(h+1)(h+1−mean)=h d_h, so d_(h+1)≥d_h as claimed.

These 43 initial pivot checks complete the rational certificate. Before all required pivots the original sequence is nondecreasing by upward closure (and, in the last case, by the leaf argument). Beyond floor(3n/4) it is nonincreasing by Beaton's isolate-free theorem. The verified intervening log-concavity joins these segments. This proves the two-exception theorem at every order. If there were isolates in the original graph they are necessarily missed by e, and their removal gives a previously covered smaller-exception case and shifts the polynomial.

The [independent split audit](pendant_audit.py) enumerates actual dominating sets in 216 graphs and verifies the support split and the neighboring-rank fraction inequality directly.
