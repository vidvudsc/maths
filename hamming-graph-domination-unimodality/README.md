# Unimodality of domination counts in every Cartesian product of complete graphs

**Proposed theorem.** For every finite Cartesian product of complete graphs, the domination polynomial is unimodal. Its coefficients at selected sizes from ceil(N/2) through N are log-concave, where N is the number of vertices. This includes every hypercube. Burcroff and O'Brien proved unimodality for two complete factors and raised the higher Cartesian product question in their concluding section. Their result on arbitrarily many *direct* factors uses a different graph product. [Original paper, Section 8](https://arxiv.org/pdf/2110.00709) · [Journal version](https://doi.org/10.1016/j.disc.2023.113508)

## A two-point difference on a uniform slice

Take alphabet sizes q₁,…,q_d≥2, omitting factors of size one. Vertices are tuples; adjacency means differing in just one coordinate. Write N=∏qᵢ, b=1+Σ(qᵢ−1) and M=floor(N/2). Each closed neighborhood has size b. An omission set is valid if it contains no whole closed neighborhood. Write f_k for the valid fraction of all k-subsets and h_k=binom(N,k)f_k for their number. The domination sequence is the reversal of h.

Choose a uniform t-subset T and two distinct ordered uniform elements i,j of T. The expected value of the validity indicators at T, T without i, T without j, and T without both, with signs +,−,−,+, is f_t−2f_(t−1)+f_(t−2). For a positive contribution T without both must be valid while each one-point deletion is invalid. There must therefore be two distinct neighborhoods E,F inside T, with i in E outside F and j in F outside E. All contributions are at most one. Summing over ordered pairs of centers gives the upper bound

    U(t) = Σ_(E,F) (b−z)² binom(t,2b−z) / [t(t−1) binom(N,2b−z)],

where z=|E∩F|, and infeasible pairs contribute zero. The ratio of binomials is the probability that T contains their union. Each summand is nondecreasing in t≥2: after removing t(t−1) its numerator is proportional to the falling factorial of t−2 of length 2b−z−2.

Write k=t−1. The identity f_k²−f_(k−1)f_(k+1)=(f_k−f_(k−1))²−f_(k−1)(f_(k+1)−2f_k+f_(k−1)) bounds the left side below by −U(t). The binomial row has ratio binom(N,k)²/[binom(N,k−1)binom(N,k+1)]=1+(N+1)/[k(N−k)]. Therefore h_k²≥h_(k−1)h_(k+1) whenever

    U(t) ≤ [(N+1)/(k(N−k))] [1−N binom(k,b)/binom(N,b)]².

The bracket is a lower bound for f_k by the union bound. For k≤M it is at least 1/2 since N≤2^(b−1) and binom(k,b)/binom(N,b)≤2^(−b). The right-hand side decreases towards the middle. It suffices to check t=M when M≥2. This gives log-concavity of h₀,…,h_M. For every k≥M the elementary down-set inequality (k+1)h_(k+1)≤(N−k)h_k gives h_(k+1)≤h_k. Thus the entire row is unimodal.

## All alphabet sizes

For a given vertex, changing one coordinate i gives qᵢ−1 possible centers whose neighborhoods overlap its neighborhood in exactly qᵢ vertices. Changing coordinates i,j gives (qᵢ−1)(qⱼ−1) centers with overlap two, the two intermediate vertices. All greater distances give disjoint neighborhoods. These facts provide the exact sum U(t), including cliques whose vertices have identical neighborhoods.

For b≥15, N≥15 and N²/[M(M−1)]≤6. For pairs at distance at least two, the union has size at least 2b−2. There are at most N² such ordered pairs. For distance one there are only N(b−1) pairs and the union has size at least b. Consequently

    N U(M) ≤ 24 N b² 4^(−b)+6 b³ 2^(−b)
           ≤ (12 b²+6 b³)2^(−b) < 1.

The last bound holds already at 15 and decreases thereafter. Meanwhile (N+1)/[k(N−k)]≥4/N and f_k≥1/2, so the sufficient inequality holds. For b≤14 the integers qᵢ−1 form a partition of b−1. The 372 nonempty partitions for totals 1 through 13 all satisfy the exact rational test at t=M; the single-vertex case is immediate. This proves the theorem.

Run `python3 -B curvature.py` for the finite certificate. Run `python3 -B audit.py` for a separate construction of small actual Cartesian graphs, subset enumeration and a check of the second-difference inequality at every rank. Priority and independent mathematical review remain outstanding.
