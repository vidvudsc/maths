# Log-concavity of the domination polynomial of a caterpillar

Remark 3.4 of *Trees and Graphs with Non Log-concave Dominating Set Sequence via AI Tools* proposes that the numbers of dominating sets by size are log-concave for every caterpillar, including those with spine vertices having no leaf attached. The authors prove the case where every spine vertex has at least one attached leaf. The target here is the entire family with no restriction on the number or spacing of leaves. [Original question](https://arxiv.org/html/2605.02193v1)

Levain Arena also lists a report on domination polynomials of paths and caterpillars with bare spine vertices. Its public description mentions a Lean-checked total-positivity inequality. The report is under expert review, and the extent of overlap with the results here is undetermined. [Levain Arena mathematics reports](https://levainarena.org/)

## Proposed proof for every caterpillar

The [complete computer-assisted proof](proof.md) covers every finite caterpillar, with unrestricted leaf counts and gaps. All 549 all-length families passed their exact certificates, including 65,946 finite block/length checks. The [alternative audit](mixed_proof_audit.py) checks the transfers and polynomial inequalities by separate implementations. Independent mathematical review and priority remain open.

## Earlier partial results

The [unrestricted eventual theorem](eventual-all.md) gives a proposed proof of strict log-concavity at all interior nonzero ranks for every sufficiently large caterpillar. The [single-run estimates](long-runs.md) remove the spacing restriction, including when the rank and all local lengths grow together. A separate exhaustive calculation verified every caterpillar through 36 vertices by checking 192,809,420 ordered components. There is no verified numerical upper bound on the size of a smallest counterexample if one exists. The all-orders argument is given in the complete proof above.

The [mixed-gap reduction](mixed-gap-reduction.md) covers every mixture of gaps through **117** bare sites, with arbitrary positive leaf counts and any number of supports. It reduces the unrestricted conjecture to 549 sufficient local tests, each with just one gap length unbounded.

The [short-gap block proof](short-gap-blocks.md) covers arbitrary mixtures of gap lengths from zero through 26 with arbitrary positive leaf counts. Its final section also covers mixed short and arbitrarily long stretches with at least seven leaves at each entry to a short stretch. Together this and the unbounded-gap proof imply that any counterexample component must contain a gap of at most 26, a gap of at least 118, and a support with at most five leaves.

The [unbounded-gap block proof](unbounded-gap-blocks.md) covers every caterpillar with at least six leaves per support, at every order with arbitrary gap lengths. It also covers every caterpillar in which each positive gap has at least 27 bare spine vertices, with arbitrary leaf counts. Both results give exact finite certificates for arbitrarily long gaps.

The [mixed-gap proof with arbitrary leaf counts](one-and-three-site-gaps.md) covers every rank whenever successive supports have zero, one or three bare spine vertices between them, in any order. It also covers supports with at least 64 leaves each and gaps of any lengths from 0 through 30.

For every caterpillar with at most one bare site between supports, the [binary-choice proof](binary-layers.md) establishes the first four interior inequalities from each end of the sequence at every order and for arbitrary leaf counts.

The [alternating-support theorem](alternating-sector.md) covers every finite order for single bare gaps and arbitrary mixtures of one-leaf and two-leaf supports, as well as the homogeneous three-leaf case. The [bare-run rank kernel](rank-kernel.md) has nonnegative order-two minors at every finite length.

The [uniform single-gap proof](uniform-gaps.md) covers every rank for any number of supports and any common positive leaf count, including one extra leaf at an endpoint. A determinant and the endpoint eigenvector weights reduce the arbitrary path length to 7,000 local polynomial certificates. The [paired-gap proof](paired-gaps.md) instead allows each support its own leaf count. It proves every rank when successive gap pairs have first length 1, 3, or 6 and arbitrary second length at least 2, with an optional initial gap of length at least 2.

## An interval criterion valid at every finite order

**Proposition.** If the inclusion-minimal closed neighborhoods of a graph are intervals in some ordering of its vertices, then its domination polynomial has log-concave coefficients. More generally, the numbers of size-k sets hitting every member of any family of nonempty intervals in a finite linear order are log-concave in k.

Label the sites 1 through n and adjoin sentinels 0 and N=n+1. A selection hits every interval exactly when none of the open gaps between successive selected sites, including the two sentinel gaps, contains an entire interval. For i<N put h(i) equal to the smallest right endpoint among intervals whose left endpoint is greater than i, or N if none exists. Then h is nondecreasing. The jump matrix has entries M(i,j)=1 if i<j≤h(i) and zero otherwise, including a zero last row. A valid selection of size k is exactly a path of k+1 jumps from 0 to N. For closed neighborhoods, hitting the minimal ones is equivalent to domination because every neighborhood contains a minimal one.

Every two-by-two minor of M with increasing row and column indices is nonnegative. Indeed if both off-diagonal entries for i<i' and j<j' are positive, then i<i'<j<j'≤h(i)≤h(i'), forcing the diagonal entries to be positive as well.

Let v₀ be the row vector with a one at 0 and zeros elsewhere, and put vₜ=v₀Mᵗ. The two-row matrix with rows v₀,v₁ has nonnegative order-two minors since the first row is supported at the first site. Right multiplication by M preserves this property by the order-two Cauchy–Binet formula. Thus the matrix with rows vₜ,vₜ₊₁ has nonnegative minors. For i≤N this says vₜ(i)vₜ₊₁(N)≥vₜ₊₁(i)vₜ(N). Multiply by M(i,N) and sum over i to get vₜ₊₁(N)²≥vₜ(N)vₜ₊₂(N). Reading the terminal counts by size proves the proposition.

**Caterpillar consequence.** Take a spine of at least two vertices with one leaf at each end and either zero or one attached leaf at every other site. Call a spine site with an attached leaf supported and any other spine site bare. Suppose each supported site has at most one bare spine neighbor. Then the entire domination sequence is log-concave, with no bound on spine length, number of branches, or lengths of consecutive bare runs.

Indeed keep the original order of the spine, inserting the leaf of each supported site immediately next to it on the side away from its bare neighbor (either side if there is none). Each leaf's two-vertex closed neighborhood is an interval. Each bare site's closed neighborhood consists of itself and its two spine neighbors and remains consecutive because neither neighbor inserts a leaf on its side toward that bare site. A supported site's neighborhood contains its leaf's neighborhood, so these intervals account for every domination condition. The proposition applies.

The stronger normalized inequality from the path/cycle conjecture fails even for stars. For a star of order n≥5 a set dominates precisely when it contains the center or contains every leaf. At ranks n−3 and n−2 the normalized counts are (n−3)/n and (n−2)/n; at n−1 the normalized count is 1. The normalized log-concavity difference at n−2 is (4−n)/n²<0. The complete proof above treats the unnormalized inequality.

Run `python3 -B verify.py` in this folder. It compares the jump count with direct subset enumeration for all 2,055 interval antichains on zero through seven ordered sites. It also checks the stated interval ordering and compares every coefficient with the separate rooted-tree recurrence for 1,430 qualifying spine encodings through spine length thirteen.

## Double brooms with unrestricted leaf counts

The [double-broom proof](double-brooms.md) removes the leaf-count bound throughout the family where every support has at most one bare neighbor on the spine. It gives log-concavity for every length and every pair of positive endpoint leaf counts using 80 exact polynomial certificates. The factors after cutting edges between two supports can each have their own lengths and leaf counts. A support between two bare vertices can keep multiple bare runs in the same component.

The [three-support extension](double-brooms.md#three-supports-with-a-short-run-on-one-side) also covers a support flanked by two bare runs when one run has length at most three, the other has arbitrary length, and all three supports have arbitrary leaf counts. It applies whenever these are the only three supports in the component after the cuts. The independent-handle argument below extends this result to two long runs.

## Three supports at arbitrary distances

The [independent-handle proof](arbitrary-handles.md) covers **all** caterpillars with three supports, allowing both runs and all leaf counts to vary without a bound. It also proves log-concavity for arbitrarily many supports separated by at least four bare sites when at most one internal support has fewer than three leaves. The finite certificates use conditional domination counts at the two sides of a support. The complete proof above covers unrestricted caterpillars.

## Sufficiently large caterpillars and the ranks near the minimum

The [bounded-gap theorem](bounded-gaps.md) gives a proposed proof of strict log-concavity at **every interior nonzero rank** once the tree is sufficiently large for a fixed bound on the number of consecutive bare spine sites. It allows arbitrary repetitions of one-leaf and two-leaf supports, as well as arbitrarily large leaf counts. The size cutoff depends on the gap bound and has not been made numerical. The argument treats the minimum-size end of the sequence, the tilted interior distribution, and the maximum-size end. In a separate 13-vertex prefix, direct enumeration gives a boundary minor of −4 and explains why the earlier induction cannot simply be repeated.

The [minimum-layer theorem](minimum-layers.md) removes all restrictions on gaps, number of supports and leaf counts for any fixed distance s≥1 from the minimum size γ. As order tends to infinity, the upper limit of d_(γ+s−1)d_(γ+s+1)/d_(γ+s)² is at most s/(s+1). The unrestricted eventual theorem above treats growing gaps and growing distance from the minimum together.

For exactly two bare vertices between every pair of supports, the [two-site gap proof](two-site-gaps.md) covers every rank with arbitrary leaf counts and arbitrary spine length. It uses denormalized Lorentzian block polynomials and an exact Hessian certificate.

The [requirement-factor calculation](requirement-factors.md) establishes a denormalized Lorentzian property for every leaf cluster and gives the exact two-site gap that prevents direct multiplication of these factors.

The [fixed-rank proof](fixed-layers.md) establishes the first four interior inequalities above the minimum at every order, allowing arbitrary leaf counts and gaps simultaneously. It gives a finite sufficient test at each specified distance from the minimum.

The [first interior rank proof](first-layer.md) establishes d_(γ+1)² > d_γ d_(γ+2) for every caterpillar with γ+2 ≤ |V|. This conclusion has no size cutoff. The argument also bounds the first three ranks after imposing local minimum sizes on individual supports and bare stretches. Run `python3 -B first_layer.py` to check its intermediate inequalities by direct enumeration on 1,083 caterpillar encodings and 122,039 occupied local rank vectors.

At the other end, the [extension-count proof](upper-layers.md) establishes strict log-concavity at the five largest interior ranks for arbitrary caterpillars of every order. For any distance i≥1 from the maximum it also gives the explicit sufficient order n≥3(i+1)². Run `python3 -B upper_layers.py` for the 120 exact finite comparisons supplementing the bound and the existing exhaustive check through order 36.

Run `python3 -B bounded_gaps.py` for the support-status transfer cross-checks and exact boundary witness. Run `python3 -B minimum_layers.py` for the independent gap-coefficient calculation, including examples with 30,000 bare sites and a leaf count of 30,000³.
