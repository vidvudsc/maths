# A vertex adjacent to all but one other vertex

**Proposed extension.** If an n-vertex graph has maximum degree at least n−2, its domination sequence is unimodal. The universal-vertex case is in the [main proof](README.md). Suppose e misses exactly z. If z is isolated, its forced inclusion shifts the universal-vertex polynomial of the remaining graph. Otherwise A=N[z] in H=G−e has size a≥2.

It suffices to prove log-concavity at ceil(n/2)+1≤k<n. The sequence already increases through ceil(n/2). At these pivots a (k−1)-set has at least two members whenever the pivot range is nonempty. If such a set omits e, it already dominates e, since at most one site is missed by e. All subsequent ordinary additions can therefore be evaluated using only the m=n−1 closed neighborhoods of H.

Use the notation P(r) and the two-addition experiment from the main proof. If e belongs to the base, the only remaining condition is hitting A. With one clause the mixed difference is nonpositive. If e is outside the base, count positive pairs of ordinary sites as before. Retain the exact contribution of A, and bound the other m−1 clauses by their worst possible contribution. There are also positive ordered pairs using e. They require the base to miss A and their other site to lie in A, giving at most 2aP(a) in conditional expectation. Finally, a k-set containing e succeeds whenever the other k−1 sites hit A, so f_k≥(k/n)(1−P(a)). The same binomial curvature test now suffices if

    2w² + (m−1) max_r (r²−w²)_+ P(r)
         + [(a²−w²)_+ + 2a + n+1] P(a) ≤ n+1.

Every term on the left is nonnegative and decreases in k for fixed n,a,w. Thus only k=ceil(n/2)+1 needs checking.

At this rank P(r)≤2^(−r). For n≥73 take w=4. The maximum of (r²−16)_+ 2^(−r) is 5/16 at r=6, by checking r=5,6 and the successive ratio thereafter. Since a≥2, 2aP(a)≤1 and P(a)≤1/4. The left side is at most 32+(n−1)5/16+1+(n+1)/4≤n+1 for n≥73. At smaller orders the [exact verifier](one_exception.py) checks each possible a at the worst rank with integer binomial coefficients, finding a sufficient w between zero and six in every case. If the upper pivot range is empty, the initial increasing segment already implies unimodality.

Thus one missing adjacency is also allowed, with no order restriction.
