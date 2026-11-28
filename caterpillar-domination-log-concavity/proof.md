# A proposed proof of the caterpillar domination conjecture

**Theorem.** For every finite caterpillar tree T, let dₖ be its number of dominating vertex sets of size k. Then dₖ²≥dₖ₋₁dₖ₊₁ for every interior k. A dominating set contains a vertex of every closed neighborhood. This covers the unrestricted statement proposed in Remark 3.4, including arbitrary consecutive bare spine vertices. [Du, Heilman and Panova](https://arxiv.org/html/2605.02193v1#S3)

The proof is computer-assisted. It uses exact integer inequalities for a finite list of polynomials. The parameters describing the order of a tree, the number of supports, the leaf multiplicities, and the lengths of bare spine segments can all be arbitrarily large.

## From trees to marked blocks

Choose a spine with supported endpoints, deleting a bare endpoint from the spine and reclassifying it as a leaf when necessary. Orders one and two are immediate. A support must be dominated inside its star, since omitting the support forces all attached leaves into the set. Thus one may cut every edge joining adjacent supports, multiply the resulting domination polynomials, and use preservation of log-concavity under convolution of interval-supported sequences. An isolated star has omission polynomial (1+x)ᵃ+x, which is log-concave by the binomial inequalities.

For a component with positive gaps, count omitted vertices, reversing the final sequence. Split the spine into blocks, keeping a binary mark on each exterior incidence. The direct count at the two possible boundary statuses is converted into a high and a low marked count. Neighboring factors use complementary mark exponents, so extracting exponent one of their common variable composes the count. The physical endpoint uses a positive combination with mean omission weight one. The [transfer construction](one-and-three-site-gaps.md) derives the change of basis. For the weak pair the high and low weights are 36/20 and −1/20. A cut before a long bare gap can use the strong weights 2 and −1.

Homogenize every block in its omission variable x, boundary marks and a slack variable y. It suffices for the normalized coefficient tables (coefficient at each multi-index divided by its factorial) to define Lorentzian polynomials. Products, identification of variables and coefficient extraction preserve the corresponding denormalized class. An interval-supported two-variable polynomial in this class gives ordinary log-concavity. A full box in omission and mark exponents has M-convex support after homogenization: it is a fixed-sum set with individual lower and upper bounds. Therefore it suffices to verify that each quadratic derivative of the normalized polynomial has at most one positive Hessian eigenvalue. [Brändén, Leake and Pak, Section 4](https://www.math.ucla.edu/~pak/papers/BCT8.pdf)

The [short-word proof](short-gap-blocks.md) treats consecutive tokens with at most four leaves and gap length at most 26. Its exact enumeration leaves 24 exceptional nonempty words and four exceptional physical initial words. Its Newton certificates also treat an arbitrary number of leaves at a token whose gap has length at most 26. The [mixed-gap reduction](mixed-gap-reduction.md) attaches the exceptional words to neighboring tokens, with a separate support split for each sufficiently large central leaf count. The standalone strong/weak gap with no attachment is handled by the final calculation in the short-word proof. Every other factor to be certified is one of 549 marked blocks, each with just its central gap r≥27 left free. This argument uses no size or rank cutoff on the component.

## The universal inequalities

Fix one such block and let N be its number of vertices outside the central gap. Write U=z+z²+z³. For a pivot with K selected vertices, taking t additional omissions changes its coefficient to

    W(t,p,q) = [z^(r+1)] U^(K−N−1−t) P_p Q_q,   t=0,1,2.

The two binary marks p,q select the exterior distance polynomials. The [distance derivation](mixed-gap-reduction.md) gives these polynomials from the two attached pieces. This expression applies in the range used below, where even after two further omissions there is a central selected vertex.

Write w=W(0,p,q), x₁=W(1,p,q), d=W(2,p,q), and A=x₁²−wd. For an available mark, write b for its increment at t=0, g for its increment at t=1, and E=x₁b−wg. With both marks available call the other t=0 increment c and the joint increment h. The sufficient inequalities are

    A ≥ 0,    8|E| ≤ 3bx₁,    x₁|E| ≤ bA,    4|bc−wh| ≤ bc.

Indeed E²≤3b²A/8 if x₁>0, and E=0 if x₁=0. In the negative Schur complement about the positive yy pivot, multiplied by w, the diagonal entries are A,b²,c² and the cross entries are E, the other mark coupling, and bc−wh. Divide each mark direction by b or c. The two-mark part has least eigenvalue at least 3/4. The sum of the squared rescaled couplings is at most 3A/4. Cauchy–Schwarz, or completing the square, proves positive semidefiniteness. With only one mark, the same argument uses E²≤b²A. With neither mark, A≥0 suffices. Mark increments from exponent one have identically zero rows and columns. This verifies all Hessians.

For each family we choose a nonnegative padding e and first suppose K≥N+3+e. The remaining common power of U has nonnegative interval-supported log-concave coefficients. The four padded local products Uᵉ P_p Q_q have the same property and the same support endpoints across the marks. With H denoting the largest omission rank outside the central gap in the block formula (the quantity `outer_maximum` in the verifier), their endpoints before padding are 2 and 3H+6. The coefficient at the pivot is consequently positive exactly when

    K−N+1 ≤ r+1 ≤ 3(K−N−1)+3H+6.

Equivalently, 0≤N+r−K≤H+r−floor(r/3). This gives the required common box. Writing Z=U^(K−N−3)P_pQ_q, the three ordinary row entries are the degree-(r+1) coefficients of U²Z, UZ and Z. Log-concavity of Z gives A≥0 by summing Z_(j−i)Z_(j−h)≥Z_j Z_(j−i−h) over 1≤i,h≤3.

To bound the coupling at the left mark, absorb the fixed right polynomial Q_q, with enough copies of U to make its coefficients positive on an interval and log-concave, into the common factor. The only remaining pair for this comparison is P₀,P₁. Reflect the construction to test the right coupling. This reduces all one-mark computations to 47 distinct endpoint pairs. Specifically let e_P be the padding that certifies the two inequalities for the P pair and i_Q the padding that makes both Q rows log-concave. Use e≥e_P+i_Q and likewise e≥e_Q+i_P. For the two-mark cross inequality retain both pairs. Additional padding for that inequality is allowed, since the unused factors on either one-mark test have log-concave coefficients.

To see what the finite tests certify, let X_i denote the degree-(r+1−i) coefficient of the common factor. The relevant table entries are linear forms in X_i. On the left these forms are given by U^(e_P+2−t)P_p, and similarly on the right. For the cross test all four forms are U^(e+2)P_pQ_q. A common monomial or common positive scale in all forms may be removed by translating the X indices or rescaling. Any such X is log-concave on an interval, extended by zero. Products indexed by more balanced tuples are greater than or equal to products indexed by more spread tuples of the same sum, by concavity of log X; if the more spread product is positive, its entire range is inside the positive interval.

Expand each of the displayed absolute-value bounds as its two signed polynomial inequalities. Each has degree two or three in the X variables. For each fixed index sum the verifier pays every negative coefficient with positive coefficients of more balanced tuples. For degrees two and three this means a source must have smallest index at least that of the demand and largest index at most that of the demand. The checker visits triples in decreasing smallest index, then increasing largest index, and only uses a positive balance with admissible largest index. It subtracts the transferred mass from that balance. Pair inequalities need only a running balance from the middle out. Successful transports prove each inequality for every common log-concave sequence X, including those coming from arbitrarily large r.

## Closing the finite ranges

If r>3(N+3+e), dominating its bare vertices requires at least (r−2)/3 selected bare vertices at the pivot. Thus every feasible pivot has K≥N+3+e, and every rank in the predicted box meets the same lower bound because N≥H. For all shorter gaps in each family, the verifier tests the support and every Hessian sign directly. It starts with the binary-window counts at r=27,28,29. For successive lengths each marked omission table satisfies

    F_r = F_(r−1) + x F_(r−2) + x² F_(r−3).

For example, after a selected vertex, keep three states for the number of trailing omissions 0,1,2. The transition is (u,v,w)↦(u+v+w,xu,xv), with characteristic polynomial t³−t²−xt−x². Boundary conditions and both fixed attachments are linear, so the same recurrence holds after the first boundary initialization. The verifier independently recalculates r=30 and the final length of every strip from the direct boundary-window transfer.

All **549** all-length certificates passed. Their finite strips total **65,946** block/length combinations. The largest padding is 128 and the largest directly required gap length is 447. An additional audit compares monomial coefficients and transport decisions against a separate expansion and maximum-flow implementation, verifies 30 exact split identities coefficientwise, and directly checks nine long-gap examples at lengths 600–602. This completes the proposed proof of the stated theorem. It has not received independent mathematical review.

## Reproducing the proof

Run in this folder with standard Python 3, with assertions enabled.

```sh
python3 -B short_gap_words.py
python3 -B -c 'from shifted_gap_blocks import cross_gap; cross_gap()'
python3 -B mixed_mark_certificate.py
python3 -B mixed_proof_audit.py
```

The first two commands supply the short-word, arbitrary-leaf and standalone-gap certificates. The third checks the remaining reduction, universal inequalities and finite strips. The fourth provides independent implementation checks. The other investigations in this folder document earlier partial results. Levain Arena also lists work on caterpillar domination polynomials with bare vertices. The extent of overlap and priority are undetermined. [Levain Arena](https://levainarena.org/)
