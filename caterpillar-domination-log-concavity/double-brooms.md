# Double brooms of every order

**Proposition (computer-assisted proof).** Attach a≥1 and b≥1 leaves to the two endpoints of a path with r≥0 internal vertices. The resulting tree has a log-concave domination polynomial for all three parameters simultaneously.

Consequently, take a caterpillar with its nonleaf vertices as the spine, and call a spine vertex *supported* if it has a leaf neighbor and *bare* otherwise. If no supported vertex lies between two bare neighbors, its domination polynomial is log-concave. Indeed delete all edges joining two supports. Either a support is selected or every one of its leaves must be selected. It is therefore dominated regardless of those edges, so deletion preserves the entire family of dominating sets. Each resulting component is a star or one of the double brooms above. The product of interval-supported log-concave sequences is log-concave under polynomial multiplication by order-two Toeplitz minors and Cauchy–Binet. The one- and two-vertex trees satisfy the claim directly.

## Adding bare vertices

Let Dᵣ(x) count dominating sets by the number selected for fixed a,b. When processing the spine from the left, keep the three polynomials for a prefix ending at a selected vertex, an unselected vertex already dominated, or an unselected vertex still needing its right neighbor. All earlier vertices are dominated. At a bare site the three polynomials (A,B,C) become (x(A+B+C),A,B). Call this linear map M. The initial column is (x(1+x)ᵃ,xᵃ,0). Upon reaching the right support, the final count is the linear functional x(1+x)ᵇ(A+B+C)+xᵇ(A+B). These facts follow by conditioning on the support being selected or all of its leaves being selected. The characteristic polynomial of M is t³−xt²−xt−x. Thus for every r≥0,

    Dᵣ₊₃ = x(Dᵣ+Dᵣ₊₁+Dᵣ₊₂).

For finite nonnegative sequences write F≼G when FᵢGⱼ≥FⱼGᵢ for all i<j, extending coefficients by zero. This order is transitive on nonzero sequences with interval support. Indeed F≼G orders both endpoints of the support. In a comparison F≼G≼H at i<j with FⱼHᵢ>0, these endpoint orders imply GᵢGⱼ>0, so multiply the two inequalities and cancel. All dominating-set sequences have interval support because any superset of a dominating set dominates.

The finite certificate below establishes D₂≼D₃≼D₄≼D₅ for every a,b. This propagates indefinitely. If U≼V≼W≼Z, then U+V+W≼V+W+Z by expanding each determinant, canceling the contribution of V+W against itself, and applying the stated orders. Multiplication of both sides by x preserves the order. The recurrence therefore gives Dₖ≼Dₖ₊₁ for k≥2.

For k≥4 the recurrence and the order give Dₖ≼Dₖ₊₁=x(Dₖ₋₂+Dₖ₋₁+Dₖ)≼xDₖ. The adjacent minors of Dₖ≼xDₖ are ordinary log-concavity. The finite certificate establishes log-concavity separately for k=2,3. At k=0 the two stars factor; at k=1 there is only one bare vertex. The elementary single-bare-vertex argument proves log-concavity in both cases. [Star factors and the single correction](../tree-domination-unimodality/separated-centers.md)

## Removing both bounds on the number of leaves

For this calculation use the number *omitted*, with Fᵣ(y)=yⁿDᵣ(1/y), n=a+b+r+2. To test Dᵣ≼Dᵣ₊₁ use P=Fᵣ₊₁, Q=yFᵣ. Reversing both selected-size sequences about the common degree n+1 reverses their order. To test log-concavity alone use P=Fᵣ, Q=yFᵣ. In both cases form H=P(y)Q(z)−Q(y)P(z). We need the coefficients of yⁱzʲ to be nonnegative whenever i<j. Call the set of antisymmetric polynomials satisfying these inequalities K.

Write hⱼ=Σᵢ₌₀ʲ yⁱzʲ⁻ⁱ. The cone K is spanned with nonnegative coefficients by (z−y)(yz)ⁱhⱼ. It is preserved by multiplication by hₘ, by yz, and by w=y+z+yz. For the first assertion expand hⱼhₘ=Σₗ₌₀^min(j,m)(yz)ˡhⱼ₊ₘ₋₂ₗ by multiplying the two sums. The other assertions follow from the basis and w=h₁+yz.

For either endpoint and any fixed number of leaves at the other, H as a function of that endpoint's leaf count a≥1 is a linear combination of four exponentials with bases 1, 1+y, 1+z, (1+y)(1+z). Indeed if the center is selected, its leaves contribute (1+y)ᵃ to an omission count. If it is omitted, every leaf is selected and the center contributes y. The two copies in H choose these possibilities independently.

Let E advance a by one, δ=E−1, and evaluate the following four polynomials in the shift at a=1:

    C₀ = 1,
    C₁ = δ,
    C₂ = (δ−y−z)δ,
    C₃ = (δ−y)(δ−z)δ.

**Finite test.** If all four CᵢH evaluated at a=1 lie in K, then H(a) lies in K for every a≥1.

To see this, put Tⱼ=(δʲ⁺¹H)(1). The shift in j on T has possible bases y,z,w because δ kills the constant exponential. Consequently Tⱼ₊₂−(y+z)Tⱼ₊₁+yzTⱼ equals wʲ times its value at j=0, which is (C₃H)(1). The generating series in t for Tⱼ is therefore

    [(C₁H)(1) + t(C₂H)(1) + t²(C₃H)(1)/(1−wt)]
    × Σₘ≥₀ hₘ tᵐ.

All its coefficients lie in K by the closure properties. Finally H(1+d)=(1+δ)ᵈH evaluated at 1 is a nonnegative binomial combination of (C₀H)(1) and the Tⱼ. This proves the finite test.

The shift operators for the two endpoints commute and preserve the four-exponential form in the opposite leaf count. We can thus apply the test twice. For each desired assertion it suffices to verify the 16 polynomials Cᵢ(left) Cⱼ(right) H at a=b=1. Each operator accesses leaf counts from 1 through 4.

Run `python3 -B double_broom.py`. The standard-library verifier directly enumerates vertex subsets of the 64 seed graphs and constructs the polynomials by integer arithmetic. All 80 tests pass, covering the three required likelihood-ratio comparisons and the two outstanding small-length log-concavity inequalities. The proof above explains why these finite tests certify the three unbounded parameters. The caterpillar conjecture still includes supports flanked by bare vertices, which can couple consecutive runs after the edge cuts.

## Three supports with a short run on one side

**Further proposition.** Let three consecutive supports on a spine carry any positive numbers a,b,c of leaves. Insert r bare vertices between the first two and s between the last two. The domination polynomial is log-concave if r,s≥1 and at least one of r,s is at most three. This includes a support with a bare neighbor on each side.

By reversal take s∈{1,2,3}. For fixed s,a,b,c the same recurrence in r holds: the middle support, the final bare run and the final support just replace the previous final linear functional with another fixed one. It suffices to show the three likelihood-ratio comparisons at r=2,3,4 and log-concavity at r=1,2,3. All three leaf counts have the same four-exponential dependence in the skew determinant as before. Apply the four-operator finite test at the two outer supports. At the middle support we use a slightly sharper version to allow cancellation.

Fix any operators on the two outer supports and let Aᵢ be the resulting CᵢH at the middle support, evaluated at unit leaf counts at all three sites. It suffices that A₀ and A₃ belong to K and that

    hₘ A₁ + hₘ₋₁ A₂ ∈ K   for all m≥0, with h₋₁=0.

Indeed these are the coefficients from the first two terms in the numerator of the generating series for T in the finite test. The remaining coefficients come from A₃ and are already in K. This test too is finite. Write Aᵢ=(z−y)Bᵢ for i=1,2. Each Bᵢ is symmetric. Let d bound the largest coordinate exponent in A₁,A₂ (take zero for zero polynomials). This bounds the coordinate degrees of B₁,B₂ as well, by polynomial division or the basis above. The polynomial tested at m equals

    zᵐ(z B₁+B₂) − yᵐ(y B₁+B₂).

For m>d+1 the first term lies strictly in the region where the z exponent exceeds the y exponent; the second lies strictly in the reverse region. Thus the test at m=d+2 establishes every larger m by translation. Testing m=0 through d+2 suffices. If both A₁ and A₂ are already in K the earlier test applies directly.

Run `python3 -B three_supports.py`. Its 18 length assertions all pass, with 36 outer-operator pairs using the refined test. The seed counts come from enumerating selections on the spine: each bare site has to see a selected spine neighbor or itself. For each valid selection, the leaves of every omitted support are forced selected. The leaves of the selected supports can be omitted in any combination. The resulting binomial coefficients give the omission counts for the verifier.
