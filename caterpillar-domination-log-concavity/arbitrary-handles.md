# Joining two handles of independent lengths

**Theorem (proposed computer-assisted proof).** For a caterpillar with three supports on its spine, the domination sequence is log-concave for all three positive leaf counts and both distances between supports. Here a support is a spine site with a leaf neighbor. More generally the number of supports can be arbitrary if every intervening run has at least four bare sites and at most one internal support carries fewer than three leaves. Endpoint leaf counts are unrestricted.

We first give the central argument for arbitrary handles. Cases with a bare run of length one, two or three in the three-support theorem follow from the [short-run proof](double-brooms.md#three-supports-with-a-short-run-on-one-side). An edge between two supports can be deleted without affecting domination, giving separate star or double-broom factors. Thus only two long runs need attention for the first assertion.

## One side of the middle vertex

Write H≼J when HᵢJⱼ≥HⱼJᵢ for every i<j, with coefficients extended by zero. This is the likelihood-ratio order used in the [length recurrence](double-brooms.md#adding-bare-vertices). Log-concavity for a nonzero interval-supported sequence H is equivalent to H≼xH. All sequences representing selections below have interval support: the families counted with a selected boundary vertex are upward closed, as are families allowed or already dominated at the end of a prefix. The waiting state on a handle of at least two bare sites is a copy of an active sequence two sites earlier.

Start at an outer support with a leaves and prolong the spine by t bare sites. Let Uₜ count by selected size when the last site is selected. The three-state recurrence in the preceding proof gives Uₜ₊₃=x(Uₜ+Uₜ₊₁+Uₜ₊₂). At the outer support the selected and omitted weights are x(1+x)ᵃ and xᵃ, respectively. The exact certificate below proves U₀≼U₁≼U₂≼U₃ for every a≥1. The sliding-sum argument propagates Uₜ≼Uₜ₊₁ to all t. Also Uₜ≼xUₜ₋₁ for t≥3, directly from the recurrence and the order. In particular Uⱼ≼Uⱼ₊₁≼xUⱼ for j≥2.

For a handle of length r≥4 let A,B,C count by the number of *omitted* vertices on the whole side. A counts selections allowed if the middle support will be selected. B counts selections already dominating the whole side. C=A−B counts the ones that still require the middle support. In selected-size coordinates these three sequences are respectively

    Uᵣ+Uᵣ₋₁+Uᵣ₋₂,    Uᵣ+Uᵣ₋₁,    Uᵣ₋₂.

The three terms correspond to the three endpoint states. Denote these selected-size sequences by A',B',C'. The orders above give C'≼A'≼B'≼Uᵣ₊₁=xA'. They also give A'≼x²C', since Uᵣ≼xUᵣ₋₁≼x²Uᵣ₋₂. Reversing about the size of the whole side yields

    B ≼ A ≼ yB,            A ≼ C ≼ y²A.

A and B are log-concave by the first pair of relations and transitivity. C is log-concave because Uᵣ₋₂ is. These properties of the side are the only ones needed below.

## Separating symmetric polynomials

Write hₘ(y,z)=Σᵢ₌₀ᵐ yⁱzᵐ⁻ⁱ. Call a symmetric polynomial positive in the Schur basis if it is a nonnegative combination of (yz)ʲ hₘ. These polynomials are closed under addition and multiplication since hₘhₙ=Σᵢ₌₀^min(m,n)(yz)ⁱhₘ₊ₙ₋₂ᵢ. A symmetric polynomial P is positive in this basis exactly when (z−y)P has nonnegative coefficients above the diagonal (y exponent less than z exponent). For a single sequence F with interval support, F(y)F(z) has this positivity precisely when F is log-concave, by the same two-by-two minors.

**Lemma.** If X,Y are log-concave nonnegative sequences on intervals and X≼Y≼yᵈX, then X(y)Y(z) is a sum of zʲ times Schur-positive symmetric polynomials, 0≤j≤d.

For a fixed total degree m, tᵢ=XᵢYₘ₋ᵢ is log-concave on its support interval. Its positive superlevel sets are intervals [l,u]. We show m−d≤l+u≤m. The first order X≼Y gives tᵢ≥tₘ₋ᵢ for i<m/2. Thus a right endpoint beyond m/2 is accompanied by its reflection, giving l+u≤m; the same bound is immediate if u≤m/2. The second order gives tᵢ≤tₘ₋d₋ᵢ for i<(m−d)/2 by comparing indices i+d and m−i in Y≼yᵈX; hence l+u≥m−d. Each interval's indicator polynomial on that diagonal is zᵐ⁻ˡ⁻ᵘ(yz)ˡhᵤ₋ₗ. Summing over the successive positive levels with their increments gives the result.

Apply the lemma twice to the side:
   
    A(y)B(z) = S + yT,
    A(y)C(z) = V₀ + zV₁ + z²V₂,

where the five named coefficients are Schur-positive symmetric polynomials. In the first identity use B≼A≼yB and swap y,z. Adding the identities gives A(y)A(z), which is symmetric. Subtract the swapped sum and cancel y−z to get T=V₁+(y+z)V₂. Consequently the pair of expressions (A(y)A(z), A(y)B(z)) is a sum of four fixed pairs with Schur-positive multipliers:

| Multiplier | First expression | Second expression |
|---|---|---|
| S | 1 | 1 |
| V₀ | 1 | 0 |
| V₁ | h₁ | y |
| V₂ | h₂ | yh₁ |

Moreover B(y)B(z) is Schur-positive. This table allows a calculation for arbitrary lengths on the left and right to use the same finite list.

## The middle support

Give the middle support b≥1 leaves. Index the two sides by L and R. Their choices are independent once the middle support's status is known. The full omission polynomial is

    F(y)=(1+y)ᵇ A_L(y)A_R(y) + y B_L(y)B_R(y).

In F(y)F(z), the term with the support omitted in both copies is Schur-positive by log-concavity of the two B sequences. For the remaining terms expand the table independently on the two sides. If either second expression is zero, only the first product remains and it is Schur-positive since (1+y)(1+z)=1+h₁+yz. Otherwise let d,e∈{0,1,2} index the rows with nonzero second expression, and put L₀=1, L₁=y, L₂=yh₁. The factor multiplying the two table multipliers is

    [(1+y)(1+z)]ᵇ h_d h_e
    + z(1+y)ᵇ L_d(y,z)L_e(y,z)
    + y(1+z)ᵇ L_d(z,y)L_e(z,y).

There are six unordered pairs. The exact certificate verifies Schur positivity for all b≥1 for each pair. This proves log-concavity of F, and reversing the sequence proves the same for counts by selected size.

Run `python3 -B gluing.py`. It applies the [four-operator leaf-count test and its refinement](double-brooms.md#removing-both-bounds-on-the-number-of-leaves) to (z−y) times each symmetric factor. The four possible exponential bases in b are exactly those of that test. For the three initial handle comparisons it computes the skew minors after reversing both selected-size sequences about their common ambient degree. In omission coordinates each initial handle polynomial is affine in (1+y)ᵃ, so the same test applies to its two-copy determinant. All nine symbolic families pass.

## Repetition along the spine

Suppose a preceding side already satisfies the two likelihood-ratio comparisons and log-concavity conditions above. Process an internal support with a≥3 leaves followed by bare sites. At the support its initial omission states are ((1+y)ᵃA, yB, 0). At a bare site the transformation in omission counts is (P,Q,R)↦(P+Q+R,yP,yQ). Let Wₜ be the active omission sequence after t bare sites. The corresponding selected-size sequence Uₜ again satisfies the same length recurrence. To start its length induction we need Wₜ₊₁≼yWₜ for t=0,1,2.

Each Wₜ is a linear combination of the two incoming A,B with polynomial coefficients. Write Wₜ₊₁=f₀A+f₁B and yWₜ=g₀A+g₁B. In the skew determinant expand the four products from the two input choices. Their multipliers are exactly the table above, its transpose when the choices are reversed, and the independent Schur-positive B(y)B(z). It thus suffices to check five skew polynomials for each of the three t values. Explicitly, in each case form Σᵤᵥ fᵤ(y)gᵥ(z)Mᵤᵥ(y,z) and subtract the swapped expression. For a table row its M₀₀,M₀₁ are its two displayed entries, M₁₀ is the swap of M₀₁, and M₁₁=0. For the fifth test set M₁₁=1 and the other three entries to zero. Run `python3 -B handle_transfers.py`. The leaf-count test based at a=3 proves nonnegative above-diagonal coefficients in all 15 families for every a≥3. The resulting orders propagate in t, and the one-side argument supplies a new qualifying side after any r≥4 bare sites.

To finish, root the construction at the one exceptional internal support, if present, or any internal support otherwise. Build each side from its outermost support toward this root. The first handle argument starts it, and the repetition step proves the conditions on each subsequent side. The middle-support calculation joins the two sides for any positive number of root leaves. This proves the stated many-support extension. The argument does not yet establish the necessary orders for chains with unrestricted short gaps or several internal supports of one or two leaves.

The obstacle for smaller leaf counts is explicit. For a=1 or a=2 at t=2, the V₁ table row contributes −1 to the y³z⁴ coefficient in the skew determinant when that row is tested individually. This can be reproduced with `kernel(a, 2, 1)[3, 4]` in `handle_transfers.py`. The total determinant includes all the table rows. Resolving this case requires controlling their joint contribution or using another invariant; this negative entry is not a tree counterexample.
