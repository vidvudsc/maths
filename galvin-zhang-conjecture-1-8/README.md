# Galvin–Zhang Conjecture 1.8: ultra log-concavity for path and cycle powers

**Theorem (proposed proof).** Let n≥0 and ℓ≥1. In either the ℓth power of the n-vertex path or the ℓth power of the n-vertex cycle, let d_k count dominating subsets of size k. Then b_k=d_k/binom(n,k) satisfies b_k²≥b_(k−1)b_(k+1) for 1≤k<n.

This is the full statement of Conjecture 1.8 in the 2024 preprint of David Galvin and Yufei Zhang. They proved unimodality for both graph families and reported numerical evidence for the stronger normalized inequality. The proof below works for arbitrary n and ℓ. A targeted literature search located no earlier resolution; priority and independent review remain open. [Original conjecture and conventions](https://arxiv.org/html/2408.12731v1)

## Deleting one vertex

Suppose n>0. Among the dominating k-sets choose one uniformly, then remove a uniformly chosen member. Let f_k be the probability that the remaining set still dominates. Each dominating (k−1)-set has n−k+1 extensions, and all extensions dominate. Therefore, whenever d_k>0,

    f_k = (n−k+1)d_(k−1)/(k d_k) = b_(k−1)/b_k.

The positive support is an interval ending at n. Consequently it suffices to prove f_(k+1)≥f_k whenever d_k>0 and k<n. At k=1 the deletion probability is zero. An index below the support automatically satisfies the normalized inequality.

## A comparison for bounded compositions

A bounded composition here is an ordered list of positive integers of prescribed sum N, each slot having an upper bound specific to that slot. Give all feasible lists equal weight. Mark two slots and let S be their sum. Append one more slot with a positive upper bound, keeping the total N and all original bounds unchanged. Whenever both models are nonempty,

    Pr_new(S≤a) ≥ Pr_old(S≤a)    for every integer a.                    (1)

To prove it, let A(s) count the assignments of the marked pair summing to s. Let B(t) count the assignments of the other old slots summing to t, extended by zero to all integers. With no remaining slots take B(0)=1 and B(t)=0 otherwise. B is log-concave with interval support. Indeed it is a convolution of interval indicators. One elementary justification of closure under convolution is to form the Toeplitz matrices T(f)_(i,j)=f(j−i). All their order-two minors are nonnegative for a nonnegative log-concave sequence on an interval, by multiplication of adjacent ratio inequalities and zero extension. Conversely the adjacent minors give log-concavity. Since T(f*g)=T(f)T(g), the order-two Cauchy–Binet formula proves closure, and the sum of two support intervals is an interval. All sums affecting any minor are finite.

The old unnormalized mass at s is A(s)B(N−s). The new mass is A(s)Σ_j B(N−s−j), where j ranges over the values of the appended slot. For u<v set h=v−u and t=N−v. Log-concavity with interval support gives

    B(t+h−j)B(t) ≥ B(t+h)B(t−j).                                       (2)

The arguments on the left lie between the two on the right and have the same sum. When the right side is positive, (2) follows by multiplying adjacent ratio inequalities; otherwise it is immediate. Thus new(u) old(v)≥old(u) new(v). Sum over u≤a<v and divide by the two positive totals to obtain (1).

## Cycle powers

On a labelled cycle orient the vertices clockwise. A nonempty selection dominates its ℓth power exactly when the clockwise gaps, measured in edges between successive selected vertices, are all at most M=2ℓ+1. The farthest vertex on a gap of length g is at distance floor(g/2) from the nearer end, also for a single selected vertex. Marking a uniformly chosen selected vertex turns the gap list into a uniform bounded composition of n into k slots of cap M: an ordered list together with any of the n starting labels gives one marked selection and conversely.

For k≥2, deletion of the mark merges its incoming and outgoing gaps, and succeeds just when their sum is at most M. Exchangeability allows us to use the same two named slots at each k. Going from k to k+1 appends an ordinary slot and keeps the total n fixed. By (1) the deletion probability increases weakly. This includes k=2, when the surviving singleton has one gap of length n.

## Path powers

Label the path vertices 1 through n. Add sentinel positions 0 and n+1. The successive differences between the sentinels and the k selected positions are positive and sum to n+1. The two end gaps have cap L=ℓ+1 and the k−1 internal gaps have cap M=2ℓ+1. These bounds are necessary and sufficient for domination: the distance at either path end is its end gap minus one, and each interior gap has the same distance test as on the cycle. Every feasible composition gives exactly one selection.

For k≥2, let E_k be the probability that a specified end gap plus its neighboring internal gap is at most L. For k≥3 let I_k be the probability that two specified adjacent internal gaps have sum at most M. These are the success probabilities for deleting an end selection and an interior selection. The end gaps are interchangeable, and the internal gaps are exchangeable. Passing from k to k+1 adds an internal slot, so (1) gives E_(k+1)≥E_k and, wherever both exist, I_(k+1)≥I_k.

At each k≥3 one also has I_k≥E_k. To see this, use one end gap a and two internal gaps b,c, taking b as the neighbor of the end and c as the next internal gap. Compare a+b≤L with b+c≤M. Given b and all slots other than a,c, the slacks U=L−a and V=M−c have fixed sum, with 0≤U≤L−1 and 0≤V≤M−1. Every feasible pair has equal conditional mass. Swapping (U,V) injects the pairs with U≥b>V into those with V≥b>U: the smaller slack fits the shorter cap and the larger slack fits the longer cap. Thus Pr(V≥b)≥Pr(U≥b), proving the comparison.

At k=2 one has f₂=E₂. At k≥3,

    f_k = (2/k) E_k + (1−2/k) I_k.

Hence f₃≥E₃≥E₂ whenever the comparison is needed. For k≥3 both entries in the mixture increase weakly with k, and the weight 1−2/k on the larger entry also increases. This proves f_(k+1)≥f_k throughout the positive support.

Together the two cases prove the normalized inequalities. In the authors' conventions the empty graph has polynomial 1, the one-vertex graph has polynomial x, and the two-vertex cycle is K₂. These cases satisfy the statement directly.

## Reproducing the checks

Run `python3 -B verify.py` with Python 3.10 or later. It computes exact counts for both graph families at every order from 0 through 120 and every power from 1 through 120, testing 1,713,600 rank inequalities. An independent method enumerates the actual vertex subsets for both graph families through order 14, covering all distinct powers and the empty graph. The code also directly enumerates heterogeneous bounded compositions and checks 33,312 threshold inequalities.

Run `lean GapComparison.lean` with Lean 4.33.1 and its standard library. The theorem `append_threshold` checks the bounded-composition comparison for arbitrary capacities in its counting-matrix formulation. Take the sites to be 0 through N exactly once. Each unit matrix step adds a positive gap of at most its cap. The product over the remaining caps counts completions starting at the marked sum; A(s) counts assignments of the marked pair. The two lists in the theorem split its scores at the threshold. This file proves the matrix inequalities from the step definition, including the case of no remaining gaps. The graph bijections and the comparison of path endpoints with interiors are proved in the text above.
