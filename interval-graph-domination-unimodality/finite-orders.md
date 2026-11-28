# Checking every graph through 17 vertices

**Proposed finite theorem.** Every finite simple graph with at most 17 nonisolated vertices has a unimodal domination sequence. Isolated vertices only translate the sequence. The certificate uses a reduction to pendant edges, a shadow bound, and complete enumeration of a few residual path systems. It applies in particular to interval graphs.

## Necessary conditions at a valley

Write F_j=d_(n−j) for the number of permissible j-site omissions. The permissible omissions form a downward-closed family. If the domination sequence has a strict descent followed eventually by a strict ascent, there is a rank k with d_(k−1)>d_k≤d_(k+1) before the terminal decreasing segment. For j=n−k this gives F_(j−1)≥F_j<F_(j+1). Set s=n−2j+1. The single-deletion identity shows s>2 is necessary for the first strict inequality in the d sequence, since mean essential counts are nonnegative. Also k<floor(3n/4) by [Beaton's theorem](https://dalspaceb.library.dal.ca/server/api/core/bitstreams/6791248c-1a9b-4dd9-99af-d41ff9bdb585/content).

A strict rise from F_j to F_(j+1) requires F_j≥L_(j+1), where

    L_r = Σ_{i=1}^r binom(2i−1,i).

Indeed the minimum size of an r-uniform set family having strictly more members than its lower shadow is L_r+1. By Kruskal–Katona it suffices to use the initial segment in colex order. Up to the full r-subsets on 2r−1 sites every segment has at least as many shadow elements as members, by counting immediate incidences in those 2r−1 sites. The full segment has equality. Beyond it, the next sets use the new site and a colex segment of (r−1)-sets. Until this next block finishes, the excess over the shadow equals that smaller segment's excess. The first positive excess occurs inside this block, because the (r−1)-sets on 2r−2 sites already have positive excess for r≥2. At r=1 the first segment with excess has two singletons. This proves the formula and, by monotonicity of colex shadows, the asserted bound on F_j.

## The exact two-site clauses

With isolates removed, minimal forbidden omitted sets of size two are precisely the edges at leaves. They form disjoint stars, treating a component consisting of a single edge as a star with one leaf. Denote their positive leaf counts by a_1,…,a_h in sorted order. There are u=n−Σ(a_i+1) other sites. Omissions avoiding the leaf edges have rank counts A_j with generating function

    (1+x)^u ∏[(1+x)^(a_i)+x].

Every other minimal forbidden omission is a closed neighborhood centered outside all these stars. There are at most u such clauses. They have size r≥3 and contain only outside vertices and possibly star centers. Indeed the closed neighborhoods of star vertices already contain a leaf edge, and leaves have no neighbor outside their own star.

For a clause of size r, let E(j,r) be the maximum number of leaf-edge-avoiding j-sets containing it. This is bounded by first forcing min(r,u) outside vertices, then r−u centers if necessary, choosing the smallest stars. For the first claim, replacing a forced center by an available outside site can only increase the count. Map an omission containing the center to itself if it already contains the new site and otherwise swap the center for that site. This is injective. For the second claim, forcing a center rules out all its leaves, and the unrestricted star polynomial is coefficientwise increasing in its leaf count. Thus after fixing r sites we read the degree j−r coefficient of the remaining free sites and untouched stars. Impossible sizes give zero.

Let m_r be the number of remaining minimal r-clauses through size j. Then Σm_r≤u. Write B_i=A_i−F_i and x=F_j. Necessarily

    max(L_(j+1), A_j−Σ m_r E(j,r)) ≤ x ≤ min(A_(j−1),A_j,A_(j+1)−1).

For each 1≤d≤min(j,n−j+1), define P_d=Σ m_r(d−j+r)_+ E(j,r). Counting deletions from the B_j failed j-sets gives

    d(A_j−x) ≤ (n−j+1)(A_(j−1)−x) + P_d.

Each such j-set contains a chosen r-clause and has at least j−r deletions still containing it. These deletions remain leaf-edge-avoiding. Under F_(j−1)≥x we get the displayed necessary condition. Counting instead from *all* failed j-sets gives a second necessary condition

    d[binom(n,j)−x] ≤ (n−j+1)[binom(n,j−1)−x]
                       + P_d + (d−j+2)_+[binom(n,j)−A_j].

Here a j-set containing a leaf edge always chooses that edge as its failed clause. The other failures are charged as before. In both tests the smallest admissible x is the most permissive, because d≤n−j+1.

## Certificate and the last three profiles

The [rank verifier](finite_orders.py) enumerates the partitions describing all possible star sizes. It first bounds each sum over m_r by u times its largest summand. For profiles that survive it enumerates all joint multiplicities, allowing each unused center an extra size j+1 with zero contribution. For n≤17 only order 16 at j=6 survives. The three possible star profiles are (1,1,2), (2,2), and (2,3). In every surviving profile *all* outside vertices must generate distinct minimal three-site neighborhoods. Hence all those vertices have degree two.

Deleting all star vertices leaves a disjoint union of cycles and paths. An isolated outside vertex must attach to two distinct star centers. Each endpoint of a nontrivial path attaches to one center, with the same center allowed at the two ends. Cycles have no attachments. Edges among centers do not affect domination: each center is already dominated as soon as all of its two-site leaf clauses are hit.

The [path verifier](free_paths.py) enumerates every multiset of these components and attachments for each of the three profiles. Given the selected centers, the unselected centers force all their leaves, and the selected centers allow all their leaves. Each path or cycle factor is counted directly over the subsets of its at most ten sites, with its boundary conditions set by the chosen centers. The product gives the generating polynomial in that fiber. Summing fibers counts all dominating sets. The verifier checks all coefficients using an integer radix strictly larger than 2^16. The three families respectively give 7,355, 738, and 417 component multisets, all unimodal. This finishes the finite theorem.
