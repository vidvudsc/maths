# Log-concavity for separated internal vertices without leaf neighbors

Let T be a tree on at least three vertices. Call an internal vertex supported if it has a leaf neighbor, and bare otherwise. If distinct bare vertices are at distance at least three from one another, the domination polynomial has log-concave coefficients with interval support. In particular this covers every tree of radius at most two and allows arbitrarily many bare vertices. Priority for this special case is undetermined.

## Cutting edges

Delete every edge whose endpoints are both supported. This preserves the actual family of dominating sets. In any dominating set of the original tree, either a given support vertex belongs to the set or every one of its leaves does. Thus it is dominated from within its own star regardless of the deleted edges. All other vertices retain their entire neighborhoods. Conversely a set dominating the forest also dominates the tree.

Under the distance hypothesis, no two bare vertices are adjacent or have a common supported neighbor. In the resulting forest each component is therefore a star centered at a support, or has exactly one bare center adjacent to supports, each bearing its own leaves. Choices in different components are independent, so their polynomials multiply.

Write Qₐ=x(1+x)ᵃ+xᵃ for the polynomial of a star with a≥1 leaves. If a bare center has support neighbors bearing a₁,…,aₘ leaves, its component contributes

    (1+x) A(x) − xˢ,     A = ∏ᵢ Qₐᵢ,     s = ∑ᵢ aᵢ.

The correction deletes exactly one set: all leaves chosen and every internal vertex absent. Every other choice counted by the product dominates the bare center.

## Why deleting one set preserves log-concavity here

Extend finite coefficient sequences by zero. Put Δᵢ(f)=fᵢ²−fᵢ₋₁ fᵢ₊₁. We first show Δᵢ(A)≥Aᵢ at every index.

1. For fᵢ=binom(a,i), the ratio Δᵢ(f)/fᵢ on the support equals binom(a,i)(a+1)/((i+1)(a−i+1)). It is one at the endpoints and at least one inside, since binom(a,i)≥a and (i+1)(a−i+1)≤a(a+1) there.
2. The coefficients of Qₐ are the shifted binomial coefficients with one added at index a. Increasing a positive integer entry preserves Δᵢ≥fᵢ at that entry. The neighbor at a+1 is an endpoint. At index a−1, for a≥2, the new Δ minus the coefficient equals a(a−1)(a−2)(a+1)/12 by expansion. For a=1 the positive coefficients are 2 and 1, which satisfy the inequality.
3. The bound Δᵢ≥fᵢ is preserved by convolution of nonnegative interval-supported sequences satisfying it. To see this use the Toeplitz matrix with (i,j) entry fⱼ₋ᵢ. All order-two minors are nonnegative by log-concavity and interval support (successive positive coefficient ratios decrease). Matrix multiplication represents convolution. In the Cauchy–Binet expansion for the minor on rows 0,1 and columns k,k+1 of the product, the terms from intermediate columns i,i+1 give Δᵢ(f)Δₖ₋ᵢ(g). Discarding the other nonnegative terms yields Δₖ(f*g)≥∑ᵢ fᵢgₖ₋ᵢ. Finite support makes this a finite calculation.

Now put P=(1+x)A, and write b=Aₖ and c=Aₖ₋₁. Expanding gives

    Δₖ(P) = Δₖ(A)+Δₖ₋₁(A)+bc−Aₖ₊₁ Aₖ₋₂.

When b,c>0, multiply the inequalities c Aₖ₊₁≤b(b−1) and b Aₖ₋₂≤c(c−1). After canceling bc one obtains Aₖ₊₁ Aₖ₋₂≤(b−1)(c−1). Consequently Δₖ(P)≥2(b+c)−1=2Pₖ−1. If just one of b,c is positive, k is an endpoint of P and the bound follows from Pₖ²≥2Pₖ−1.

Decreasing Pₛ by one reduces Δₛ(P) by 2Pₛ−1; the neighboring comparisons only improve. Interval support persists: an interior coefficient of P is the sum of two positive integers and endpoint deletion merely shortens the interval. Thus the corrected component polynomial is log-concave. Finally, interval-supported log-concave sequences stay log-concave under convolution by the same Toeplitz argument. This proves the assertion for the whole tree.

More generally, without any spacing hypothesis, every component left by the edge deletion that contains at most one bare vertex has a log-concave factor. This gives a way to strip such components during counterexample search. Convolution by an interval-supported log-concave factor preserves unimodality: convolve the first differences of a unimodal sequence, which have only a positive block followed by a negative block, and use the nonnegative order-two Toeplitz minors to see that the negative block can overtake the positive block at most once. Thus any nonunimodal tree must still have a nonunimodal product after removing all of these factors.
