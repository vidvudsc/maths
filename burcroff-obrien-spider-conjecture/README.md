# Burcroff–O’Brien’s conjecture on deleting a leaf from a spider

A spider consists of paths joined at a single center. Let S have a legs of length one, b of length two and c of length three. Delete one leaf to obtain S′. Burcroff and O’Brien conjecture that both domination polynomials are unimodal and that some pair of maximizing set sizes differ by at most one. Ties are allowed. This is Conjecture 2.7 in the published paper and 3.7 in the preprint. The authors explain that resolving it implies unimodality for spiders with arbitrarily long legs. [Published paper](https://doi.org/10.1016/j.disc.2023.113508) · [Preprint, Conjecture 3.7](https://arxiv.org/pdf/2110.00709)

Wang's June 2026 manuscript claims log-concavity for each short-legged spider. Burcroff and O'Brien previously verified their base cases through 400 legs. The further assertion about comparing the two modes after a deletion is the research target here. A targeted literature search located no proof of the full comparison. [Wang's manuscript](https://www.researchgate.net/publication/405734171_Log-concavity_of_domination_polynomials_for_spiders_with_legs_of_length_at_most_three)

## Proposed resolution

The [computer-assisted proof](proof.md) establishes both assertions for arbitrary numbers of legs. It proves unimodality separately and bounds the change in maximizing size under all three forms of leaf deletion. The finite certificates use exact arithmetic. Independent mathematical review remains outstanding.

## Exact counting formula

Let D(x) count dominating sets by selected size. Conditioning on the center gives

    D(x) = x^(b+c) [ x(1+x)^(a+c)(2+x)^(b+c)
                   + x^a(2+x)^b(1+3x+x²)^c − 1_{a=0}(1+x)^c ].

For a selected center the factors for legs of lengths one, two and three are 1+x, x(2+x), and x(1+x)(2+x). For an omitted center they are x, x(2+x), and x(1+3x+x²), before enforcing domination of the center. When a=0 the sets missing all its neighbors have weight x^(b+c)(1+x)^c, which explains the subtraction. Leaf deletion either decrements a, converts a length-two leg into a length-one leg, or converts a length-three leg into a length-two leg.

The checker compared all 8,775 distinct deletion types across 3,276 triples with at most 25 legs, including the zero-leg boundary for the counts. Each mode comparison passed. The counts also match direct enumeration of vertex subsets on all 147 triples with at most 15 vertices. Run `python3 -B verify.py` in this folder.

## An infinite case of the mode comparison

**Proposition.** Take c=0, a≥2, and any b≥0. Delete a length-one leg. If s is the smallest maximizing size for the smaller spider, the smallest maximizing size for the larger spider is s or s+1.

Define T_m=x(1+x)^m+x^m for m≥1, the domination polynomial of a star with m leaves. Put m=a−1, g=T_m and f=T_(m+1). The two spider polynomials have the common factor [x(2+x)]^b times g and f respectively. We show that g,f,xg are ordered in monotone likelihood ratio. For adjacent indices this requires

    f_(k+1)g_k−f_k g_(k+1) ≥ 0,       f_k g_k−f_(k+1)g_(k−1) ≥ 0.

The sequence g is log-concave. Its reverse is (1+x)^m+x; compared to the binomial inequalities only the rank-two inequality can weaken. There the difference is binom(m,2)²−(m+1)binom(m,3), which is nonnegative by the computation below. For the adjacent comparisons use f=(1+x)g−x^m. Away from the correction both differences are g_k²−g_(k−1)g_(k+1). The only adverse corrections are in the first inequality at k=m−1 and the second at k=m. At these positions the respective differences are

    binom(m,2)²−(m+1)binom(m,3)−binom(m,2) = m(m−1)(m−2)(m+1)/12,
    (m+1)²−binom(m,2)−(m+1) = m(m+3)/2.

Both hold for every m≥1, including the zero-binomial boundary cases. Each sequence is positive on an interval, and both left and right support endpoints are nondecreasing along g,f,xg. The adjacent comparisons therefore imply every ordered two-column minor is nonnegative. Convolving all rows with [x(2+x)]^b preserves these signs by the two-by-two Cauchy–Binet formula, since the Toeplitz matrix of an interval-supported log-concave sequence has nonnegative order-two minors.

For two such ordered nonnegative rows, the smallest maximizing index of the second is at least that of the first. Indeed, if the second's first maximum came earlier, compare the two rows at their two first maxima. The ordered minor would be negative, using the strict inequality for the first row at the earlier index. Thus the first mode of the middle row lies between that of the first and its translate by one from the last. Both spider rows are log-concave by the star argument and convolution. This proves the proposition at unbounded leg counts. The complete proof above treats the other deletions and unbounded c.
