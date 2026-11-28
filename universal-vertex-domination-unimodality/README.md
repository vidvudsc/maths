# Domination unimodality for every graph with a universal vertex

**Proposed theorem.** Let G be a finite simple graph with a vertex adjacent to all the others. Write d_k for the number of dominating sets of size k. Then the sequence d_0,…,d_n is unimodal. More precisely d_k²≥d_(k−1)d_(k+1) for ceil(n/2)≤k<n.

Beaton and Brown singled out this family in their open-problems section and verified graphs through order ten. Zhang proved unimodality for n≥8192. The argument here covers every order. The statement concerns unimodality and upper-half log-concavity. Priority and the full mathematical proof have not been independently refereed. [Beaton and Brown, Section 4](https://arxiv.org/pdf/2012.11813) and [Zhang](https://arxiv.org/abs/2111.00641).

The [two-exception proof](pendant-reduction.md) gives the further all-orders extension to maximum degree at least n−3. Its first stage reduces to 212 tuples and its second stage resolves every one. The [one-exception proof](one-exception.md) is a shorter intermediate case.

## Counting two additions

Fix a universal vertex e and suppose n≥2. On the m=n−1 other sites, the sets dominating G without e are exactly those that hit each closed neighborhood of H=G−e. These are at most m distinct nonempty clauses. Every set containing e succeeds. Let f_k=d_k/binom(n,k). It is nondecreasing, and f_k≥k/n.

Take a uniform (k−1)-set S and two distinct further sites i,j uniformly in order. By exchangeability Δ²f=f_(k+1)−2f_k+f_(k−1) is the expected value of the full success indicator minus both single-addition indicators plus the base indicator. A positive contribution requires S+i and S+j both to fail while S+i+j succeeds. This requires e outside S and different from both added sites.

Fix such a base S omitting e. If positive pairs exist, at least two distinct H-clauses are missed. With only one missed clause, any pair hitting it already succeeds on at least one single addition. Among missed clauses let r be the smallest size and s the largest, counted at distinct clauses in the case of ties. Every positive pair meets a fixed shortest missed clause E. Orient it by putting a member i of E first (ties may be broken arbitrarily). Since S+i still fails, choose deterministically a clause missed after this addition. Its size is at most s and the other member of the pair must hit it. Thus the number of ordered positive pairs is at most 2rs.

For any w≥0 we have

    2rs ≤ r²+s² ≤ 2w² + Σ_{A missed} (|A|²−w²)_+.

The last bound also dominates the count if there are no positive pairs. Conditional on e outside S, an a-element clause is missed with probability

    P(a)=binom(m−a,k−1)/binom(m,k−1)=(n−k) falling a / (n−1) falling a.

Falling factorials here count ordered draws without replacement. Take P(a)=0 if a>n−k. Define

    T = 2w² + m max_{1≤a≤m} (a²−w²)_+ P(a).

The probability that e is outside S is (n−k+1)/n. The number of ordered choices beyond S is (n−k+1)(n−k). Dropping negative contributions therefore gives Δ²f ≤ T/[n(n−k)].

## Conversion to coefficient log-concavity

The ratio of the middle squared binomial coefficient to the two neighboring coefficients' product is 1+λ with λ=(n+1)/[k(n−k)]. If T≤n+1 then Δ²f≤λ(k/n)≤λ f_k. Since f_k is nondecreasing,

    f_(k−1) f_(k+1)−f_k²
      = f_(k−1) Δ²f−(f_k−f_(k−1))² ≤ λ f_k².

Multiplying by the neighboring binomial coefficients proves ordinary log-concavity.

## A uniform elementary bound for T

For given n the worst k in the upper half is ceil(n/2), since P(a) decreases in k. First take n=2h, so m=2h−1 and n−k=h. For the next odd n=2h+1 at its central rank, n−k still equals h and m increases by one. For every a≥1 the product m P(a) cannot increase, since its denominator after cancellation is (m−1) falling (a−1). The extra clause length beyond the old m has P(a)=0. Thus the same w works for the odd order immediately following every even order.

* If 1≤h≤8, take w=0. The maximum of a²P(a) occurs among a=1,2,3 within the support. For a≥3 the ratio of successive terms is at most (4/3)²/2<1 because (h−a)/(2h−1−a)≤1/2. Multiplying by m, the first two possible values are h and 2h. For a=3 and h≥3 the value is 9h(h−2)/[2(2h−3)]. This is ≤2h+1 since h²−10h+6≤0 on 3≤h≤8.
* If h≥9, take w=2. Positive terms start at a=3. The ratio of the term at 4 to that at 3 is 12(h−3)/[5(2h−4)]≥1. For a≥4 the ratio is at most (21/12)/2<1, since ((a+1)²−4)/(a²−4) decreases there. Thus the maximum is at a=4. Its contribution gives

      T = 8 + 3h(h−3)/(2h−3) ≤ 2h+1.

  The last inequality is h²−11h+21≥0, which follows by writing h=9+t and expanding as t²+7t+3.

This proves T≤n+1 in the entire upper half. The lower half increases weakly through ceil(n/2), since f increases and the binomial coefficients increase up to that rank (allowing equality). All coefficients from rank one onward are positive. Log-concavity in the upper half makes their successive ratios nonincreasing there, proving unimodality. The one-vertex graph has polynomial x.

## Checks

Run `python3 -B verify.py` from this folder. It computes the finite inequality independently using binomial coefficients, checks the positive-pair counting bound by enumerating clause families, and counts dominating sets directly on all labelled graphs obtained by adjoining a universal vertex to a graph on at most six vertices. The proof applies to arbitrarily many vertices.

Lean 4.33.1 also checks the general ordered-pair bound with `lean PairCount.lean`. It also checks the final polynomial inequalities in the small- and large-order cases. Its counting theorem takes an undirected relation, a set meeting every edge and a degree bound on that set. In the application these come respectively from positive pairs, the shortest missed clause and a missed clause after the first addition. The probability argument, the binomial bounds and their application to dominating sets are given in the mathematical proof above.
