# Mixtures of one- and three-vertex gaps with arbitrary leaf counts

**Theorem (proposed computer-assisted proof).** If successive supports in a caterpillar have zero, one or three bare vertices between them, the numbers of dominating sets of each size are log-concave. The spine can have any length, each support can have its own positive number of leaves, and the inequality holds at every rank. Use a spine with supported endpoints, absorbing a bare endpoint into the leaves of its neighbor where necessary. Paths of order one or two can be checked directly.

**Mixed-gap consequence.** If every support has at least 64 leaves, arbitrary mixtures of gap lengths from 0 through 30 also give log-concavity. With at least 48 leaves at each support the same holds for gaps through 30 of lengths congruent to 0 or 1 modulo 3.

An edge between adjacent supports can be cut, since each support is dominated by itself or its selected leaves. The two sides have independent domination conditions. Their omission polynomials multiply and ordinary log-concavity on an interval is preserved. It suffices to consider positive gaps. Reversing the omission counts recovers the dominating-set counts.

## Encoding a gap

For a gap of length r let G be the two-by-two polynomial matrix counting allowed subsets of its bare vertices, weighted by x per omission. Both matrix indices specify the adjacent support statuses in the order selected, omitted. The only test is that each bare vertex has a selected vertex in its closed neighborhood. For r=1,

    G = [[1+x, 1+x], [1+x, 1]].

At either end introduce a binary mark with two possible omitted-support weights H,L. A selected support always has weight 1 at that end. The choices used below are

| Pair | H | L |
| --- | ---: | ---: |
| Normal | 7/2 | 0 |
| Weak | 3/2 | 1/2 |
| Strong | 9 | −7 |
| Additional mixed-gap pair | 7/2 | −1 |

Write V = [[1,1],[L,H]]. For a gap whose left and right pairs are prescribed, use the polynomial matrix M = V_left⁻¹ G (V_right⁻¹)ᵀ. Encode its row and column by mark exponents 0 for low, 1 for high. A neighboring support block encodes high by 0, low by 1. Equating mark variables and extracting exponent one joins matching choices. Summing over both indices implements G exactly. At an outer endpoint contract against a nonnegative linear form which chooses the high weight with probability (1−L)/(H−L) and the low weight with the remaining probability. The mean weight is 1, so this removes the fictitious incidence. Homogenize all polynomials with y. The resulting specialization at y=1 is the physical omission polynomial.

A homogeneous polynomial is denormalized Lorentzian when division of each coefficient by the factorials of its exponents gives a Lorentzian polynomial. We use closure under products, identification of variables and extraction of one coefficient in a variable. In two variables the property gives ordinary coefficient log-concavity. These facts allow a proof by local certificates for the gap and support factors. [Brändén, Leake and Pak, Section 4](https://www.math.ucla.edu/~pak/papers/BCT8.pdf)

For either one or three bare vertices, the gap factors using normal/normal and weak/strong pairs are denormalized Lorentzian. Reflection also allows strong/weak. The exact gap verifier computes M up to a positive scalar, homogenizes to its minimum possible total degree, checks nonnegative coefficients and the symmetric exchange axiom for its support, and tests every quadratic derivative. For the mixed-gap consequences it verifies normal/normal at every stated length and the additional mixed-gap pair at both ends at all lengths through 30.

## Support blocks

Inside a block with h consecutive supports, internal gaps have length one or three. For a support-status string s, write sᵢ=1 for selected. Its contribution has the form

    x^(h−Σsᵢ) (1+x)^(Σaᵢsᵢ) ∏ᵢ Gᵢ(sᵢ,sᵢ₊₁)

times the two external weights. Here a one-vertex gap contributes 1+x if either neighbor is selected and 1 otherwise. Three bare vertices contribute 1+3x+(1+sᵢ+sᵢ₊₁)x². Omitting one always works. If two are omitted, the sole middle selection always works, and the two end selections work according to the opposite external support status. Each exterior end contributes its indicated high or low weight if its support is omitted and 1 otherwise. Put N=Σaᵢ+(number of one-vertex gaps)+2(number of three-vertex gaps) and homogenize to N+2. Each fixed pair of marks has a positive coefficient at all ranks from 0 through N, and no other ranks. For the blocks with nonnegative weights this follows from the all-selected string. The signed blocks are singletons, used at a≥637 with a strong incidence and at a≥64 with the additional mixed-gap pair. There the coefficient at rank one is a+w_left w_right>0, and all other ranks are the binomial coefficients. The full support is the homogenized box of exponents for x and the two marks, hence M-convex. For example it is the support of (x+y)^N(u+y)(v+y).

Use the following partition of the support sequence.

1. A small support has 1 through 47 leaves, a medium support has 48 through 636, and every other support has at least 637. Consider a maximal run of small supports. Among its pairs the only exceptions to the normal/normal certificate are (1,2), (1,3), (1,4) and their reversals, all with gap length one.
2. A run of length at least three can be tiled by certified normal/normal blocks. Peel off triples while leaving a final segment of length 3, 4 or 5. All triples work. For length four use two pairs if possible, otherwise use the whole four, reflecting so that its first pair is exceptional. For length five use a pair and a triple if either outer pair works, otherwise use the whole five. A run of length two whose pair works is itself a normal block.
3. Each remaining run is a singleton or an exceptional pair. If it touches a medium support, assign it to one such support, choosing either if there are two. Each medium support together with its assigned runs is a single normal/normal block. Each remaining short run forms a weak/weak block. Its existing neighbors have at least 637 leaves and use a strong incidence toward it.
4. Keep each support with at least 637 leaves as a singleton, using a normal incidence elsewhere. All exterior incidences can use their prescribed endpoint average. Every internal boundary now uses a certified gap factor.

For the mixed-gap consequences choose singletons everywhere, using either (7/2,−1) at every incidence for a≥64 or normal/normal everywhere for a≥48. No support block then contains an internal gap.

## Exact local certificates

Let W(k,p,q) be the coefficient of xᵏuᵖvᑫ after suppressing y. To form the Hessian of an order-(N+2−2) derivative of the normalized polynomial, increment the coordinates for the chosen row and column in W. Incrementing y leaves (k,p,q) unchanged. Full support makes the yy pivot W(k,p,q) positive wherever a derivative can contribute. At ranks above N the entire derivative vanishes. The principal minors of minus the Schur complement certify that there is at most one positive eigenvalue.

For a singleton W=binom(a,k)+1_{k=1}w_left w_right. All derivatives agree with the binomial baseline except at k=0 or 1. Hessian entries there have degree at most three in a. The Schur-complement test clears denominators by multiplying the complement by the pivot, so its three-by-three determinant has degree at most 18. For each of the required large-leaf choices the verifier checks all forward differences through order 18 at the stated starting value. Newton's expansion proves the signs at every subsequent integer. The finite weak blocks and small normal blocks are checked at each rank by the same principal-minor criterion. The small-block tests include 212,064 triples, 53,016 four-support cases and 6,768 five-support cases with their indicated gap lengths.

For a medium support with a leaves, split the block by whether this support is selected. Its table has the form (1+x)^(a−48) U + A, where U is its selected table at a=48 and A its omitted table. Each side can be empty or one of 53 short strings attached by a gap of length one or three. Reflection leaves 5,778 unordered side pairs. The two-site short strings always have a one-vertex gap internally. In each case the verifier checks U at every rank. Its full support follows from the all-selected string. The selected table therefore stays denormalized Lorentzian as a increases, by multiplication by (x+y)^(a−48). Beyond deg A all Hessians equal the selected-table Hessians. In the remaining ranks the verifier checks every a from 48 through 636.

The C++ checker performs Pascal updates by exact multiword addition. For determinant signs it encloses coefficients between integer multiples of the same power of two, using 28 leading bits. It tests lower bounds on the positive terms against upper bounds on the negative terms. Products involve at most four factors and fit in unsigned 128-bit arithmetic. Indeterminate signs are returned to the Python full-precision Schur-complement test. The complete run passed 164,246,184 block/rank checks with zero indeterminate signs. Independently, multiplying marked factors on 100 seeded caterpillars recovered every coefficient from a rooted-tree recurrence, including examples with signed endpoint weights.

Reproduce the certificates from this folder. Set CHECKER to a scratch executable path.

```sh
c++ -O3 -std=c++17 moment_medium.cpp -o "$CHECKER"
python3 -B latent_gaps.py local
python3 -B latent_gaps.py small
python3 -B latent_gaps.py medium --checker "$CHECKER"
python3 -B moment_gap_factors.py
```

A direct extension to two-vertex gaps fails for these local factors. For three one-leaf supports with consecutive internal gaps of lengths one and two, take normal exterior pairs. At omission derivative index five and both marks zero the principal Hessian on y,x and the right mark is [[256,18,102],[18,0,18],[102,18,0]], with determinant −16,848. Its trace is positive, so this Hessian has two positive eigenvalues. This is an obstruction to the particular block certificate.

This gives a component of the [Du–Heilman–Panova caterpillar conjecture](https://arxiv.org/html/2605.02193v1#S3). General mixtures of leaf counts and gap lengths remain unresolved in this argument.
