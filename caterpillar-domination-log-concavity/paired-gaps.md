# Repeating pairs of gaps with independent leaf counts

Choose an orientation of the support path. If its list of gap lengths can be partitioned into successive pairs

    (r₁,s₁), (r₂,s₂), …,      rᵢ ∈ {1,3,6},  sᵢ ≥ 2,

then the domination polynomial is log-concave at every rank. One initial unpaired gap of any length at least two is also allowed. Every support may have an arbitrary positive number of leaves, independently. For example this includes any number of gaps all of length three, and alternating gaps of lengths one and arbitrarily large independently chosen lengths. The same proof also covers any list of gaps of length at least two when every internal support has at least three leaves, apart from one unrestricted internal support. Edges directly joining supports may be cut first and the resulting factors multiplied.

## The boundary data and the two-support step

Use the likelihood-ratio order ≼ on interval-supported coefficient sequences, so F≼G means FᵢGⱼ≥FⱼGᵢ for i<j. In omission counts let A be the side polynomial allowed when the next support is selected, B count sides already dominated, and C=A−B. The [handle lemma](arbitrary-handles.md) uses the conditions

    B ≼ A ≼ yB,     A ≼ C ≼ y²A,     C ≼ yC.

They imply log-concavity of all three polynomials. An empty side has A=B=1 and C=0 and directly satisfies the input decomposition below. On adding a support with a leaves start with states (P,Q,R)=((1+y)ᵃA,yB,0). Each appended bare site maps these to (P+Q+R,yP,yQ). At the end the output is A'=P+Q+R, B'=P+Q, C'=R. These are the actual active, dominated and waiting states of the path recurrence. For at least two appended bare sites the final waiting state is y² times an active state. These sequences have interval support by upward closure in the selected vertices after enforcing the required end states.

By the handle lemma, the tensor of input products AA,AB,BA,BB (first argument y, second z) decomposes into five templates with independent Schur-positive multipliers. One has just AA=1, another just BB=1. For d=0,1,2 the remaining ones have AA=h_d, AB=L_d, BA=L_d(z,y), BB=0, where L₀=1, L₁=y, L₂=y(y+z) and hₙ=Σⱼ₌₀ⁿ yʲzⁿ⁻ʲ. Empty input can be represented with the d=0 and BB templates. Thus to prove an output comparison f≼g it suffices to apply f(y)g(z)−f(z)g(y) to each template and verify nonnegative coefficients above the diagonal (y exponent less than z exponent). Multiplication by a symmetric Schur-positive polynomial preserves this cone.

For each r=1,3,6 apply the support update and r bare steps, then the next support update and s bare steps. For s=2,3 the verifier certifies all five output comparisons on all five input templates. Both support leaf counts vary freely. For arbitrary s≥4 it verifies instead the initial consecutive active comparisons as follows. Let Wₜ denote the active omission count with t bare sites after the second support. The verifier checks Wₜ₊₁≼yWₜ at t=0,1,2. In selected-size coordinates these are U₀≼U₁≼U₂≼U₃. The recurrence Uₜ₊₃=x(Uₜ+Uₜ₊₁+Uₜ₊₂) propagates that order since replacing the smallest of three summands by the largest increases their sum in the order. It also gives Uⱼ₊₁≼xUⱼ for j≥2. The three ending selected states are Uₛ,Uₛ₋₁,Uₛ₋₂. As in the handle lemma their order and the two consecutive upper bounds give all five side comparisons for s≥4. These statements concern the full side after summing the five input templates, so the propagation never has to treat a single template as a physical graph.

This proves closure under any number of qualifying pairs. An initial single gap of length ≥4 qualifies by the endpoint handle lemma; at lengths two and three the verifier checks the actual empty input A=B=1 with arbitrary first leaf count. Finish at the last support by the middle-support lemma with the other side empty. For the separate assertion about internal supports with at least three leaves, the earlier one-support lemma covers lengths ≥4. The verifier checks the same update at lengths two and three for all a≥3. Build both sides toward the one exceptional internal support and apply the same middle-support lemma there.

## A finite comparison with two unbounded leaf multiplicities

For each leaf-count variable use the four shift operators C₀,C₁,C₂,C₃ in the [one-variable proof](double-brooms.md#removing-both-bounds-on-the-number-of-leaves). Each skew polynomial is a linear combination of the four exponentials in each variable separately because each copy independently selects or omits the support. Denote the cone of skew polynomials nonnegative above the diagonal by K. The generating-series proof for one variable reduces its certificate to three families of linear tests at the base count:

    C₀,    C₃,    hₘ C₁ + hₘ₋₁ C₂  (m≥0).

Here and below h₋₁=0. Operators on different leaf counts commute and leave the exponential form in the other variable intact. It suffices to check all products of these tests at the two base leaf counts: first fix a test on the second variable, apply the one-variable lemma in the first, then use all the resulting tests in the second.

When one index is fixed the resulting strip hₘA+hₘ₋₁B is finite to check by the separation argument below. When both vary, the required polynomials are

    Vₘₙ = hₘhₙA + hₘ₋₁hₙB + hₘhₙ₋₁C + hₘ₋₁hₙ₋₁D,

where A,B,C,D are the C₁/C₂ combinations on the two axes. The cases m=0 or n=0 are single strips. For m,n≥1, with d=m+n, the identity hᵢhⱼ−yz hᵢ₋₁hⱼ₋₁=hᵢ₊ⱼ gives

    Vₘₙ = yz Vₘ₋₁,ₙ₋₁ + h_d A + h_d₋₁(B+C) + h_d₋₂ D.

If the last three terms together belong to K, the induction advances. At a small d where this sufficient comparison fails, directly checking every Vₘₙ with m+n=d also advances the induction.

For the finite cutoff write each skew polynomial Pⱼ=(z−y)Sⱼ, where Sⱼ is symmetric. Its maximum coordinate exponent is bounded by that of Pⱼ. The strip Σⱼ h_d₋ⱼPⱼ equals Σⱼ(z^(d−j+1)−y^(d−j+1))Sⱼ. When d exceeds the maximum coordinate exponent of all Pⱼ plus the number of terms, these two translated groups lie strictly on opposite sides of the diagonal. Incrementing d just translates each group, preserving all its signs. This justifies the finite cutoff for the double-strip induction as well as for the single strips.

Run `python3 -B block_transfers.py`. All 255 transfer comparisons pass in exact integer arithmetic, including both unbounded leaf-count axes and the endpoint checks. The length recurrence handles the unbounded second gap.

The command also compares every coefficient on 100 seeded examples with the separate rooted-tree recurrence, allowing the leaf counts, the longer gap lengths and the number of repeated blocks to vary.
