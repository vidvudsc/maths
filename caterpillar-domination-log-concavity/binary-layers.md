# The next finite ranks when bare vertices are isolated

Assume there is at most one bare spine vertex between consecutive supports and any positive number of leaves on each support. Then d_(γ+s)² ≥ d_(γ+s−1)d_(γ+s+1) for each s=1,2,3,4. The same inequalities hold at distances s=1,2,3,4 below the maximum size. Here γ is the number of supports. These statements apply at every tree order.

## Replacing a leaf cluster with binary choices

Designate one leaf at each support. Measure size above the obligatory contribution of one vertex per support. When a support is selected, every leaf independently contributes zero or one according to whether it is selected. When the support is absent all leaves must be selected; assign the designated leaf contribution zero and all other leaves contribution one. Conditional on the support status this is a bijective description. Thus each leaf gives a binary rank. It can be represented by two diagonal matrices, one for each rank, indexed by the unchanged support status in order (+,−). For the designated leaf the pair is (I,E), and for every other leaf it is (E,I), with E=diag(1,0).

A single bare site contributes zero or one. Its rank-zero matrix is one except at (−,−), and its rank-one matrix is all ones. For a zero-length gap the single constant matrix is all ones. Multiply these matrices along the spine and sum over the initial and final statuses to obtain the count. This construction has one degree variable per leaf and per bare site.

## Four differing binary choices

In the product of two copies of the rank polynomial, group pairs by the sum of their two assigned bits at each feature. A local total of zero or two fixes that bit in both copies. Only positions with total one permit the copies to differ. Suppose there are four such positions. For any bit string u on those positions, let W(u) be its count after fixing every other position, and write ū for the bitwise complement. We claim

    Σ W(u)W(ū) over |u|=2   ≥   Σ W(u)W(ū) over |u|=1.             (1)

Absorb each string of fixed matrices into an adjacent marked position. This gives a row vector at the first marked site, a matrix at each of the two middle marked sites, and a column vector at the last marked site, for each bit value. All vectors have first entry at least their second. Every matrix is either diagonal with first entry at least its second or nonnegative and nonincreasing along each row and each column. These alternatives are closed under multiplying fixed matrices: two diagonal matrices stay diagonal, a monotone diagonal scales the rows or columns of a monotone matrix preserving both orders, and the product of two monotone matrices preserves the row order from the left and the column order from the right. The boundary vectors of ones obey the required order too.

Both sides of (1) are separately linear in each of the eight vectors or matrices, since u and ū take opposite bits at each marked site. Decomposing each object by the level sets of its entries therefore reduces (1) to finitely many zero-one cases. The two nonzero vector types are (1,0) and (1,1). The nonzero matrix types in row-major order are

    1000, 1100, 1010, 1110, 1111, 1001.

The first five are the nonempty upper sets of a two-element by two-element status order, and the last is the identity. A zero object makes every term vanish. The verifier checks all 2⁴·6⁴ = 20,736 cases with integers. The smallest difference in (1) is zero.

## Recovering the second interior inequality

The total rank in two copies is four. If two positions have total two, only the middle split (2,2) is possible. If one position has total two, there are two marked positions with total one. Once the common bit is frozen the required inequality is

    W(00)W(11) ≤ 2W(10)W(01).

Split the chain at the shared binary boundary between the two marked positions. The two component sums both favor + by the order of the matrices, so the [two-feature comparison](first-layer.md#increasing-two-different-ranks) applies verbatim. When four positions have total one, use (1). Summation over all patterns proves the claimed inequality, including repeated supports and zero-length gaps.

## Up to eight differing binary choices

For an arbitrary fixed total pattern in the two copies, suppose there are 2m differing positions and j positions with both bits one. The middle split has rank j+m; the adjacent split has rank j+m−1 in the first copy. The required comparisons conditionally are the central and adjacent coefficients of

    H(x) = Σᵤ W(u)W(ū) x^|u|.

As above, fixed features can be absorbed and each of the 4m objects independently expanded in zero-one types, by separate linearity. Split the chain of differing positions at its middle boundary. A half with m positions gives an array Aₖ(p,q): the two copies end at statuses (p,q), their assignments are complementary, and the first has k ones. A single differing position at the outer endpoint with bit vectors a,b starts with A₀(p,q)=a(p)b(q) and A₁(p,q)=b(p)a(q). Extending by matrices U,V appends the zero/one choice to the first copy and the opposite choice to the second:

    A'ₖ = Aₖ (U ⊗ V) + Aₖ₋₁ (V ⊗ U).

The right half is read backwards, transposing its matrices. Transposition preserves the six allowed types. Consequently both halves range over the same arrays. With B the right array, the exact central difference is

    [xᵐ]H − [x^(m−1)]H = Σₖ Aₖ · (Bₘ₋ₖ − Bₘ₋₁₋ₖ).

Indices outside the array have value zero. Each array may be divided by its positive integer common divisor, since comparison is homogeneous in each half. The complete integer check in `binary_pairs.cpp` obtains the following counts.

| Differing positions | Distinct half arrays up to scaling | Ordered half pairs checked |
|---:|---:|---:|
| 2 | 4 | 16 |
| 4 | 46 | 2,116 |
| 6 | 739 | 546,121 |
| 8 | 12,762 | 162,868,644 |

Every central difference is nonnegative. Entries in a half of length ≤4 are sums over at most 16 bit strings and 4³ pairs of intermediate statuses, so they are at most 1024. All products and sums fit the signed 64-bit accumulator. Compile with a C++17 compiler and run the resulting executable. The separate `binary_layers.py` checks the four-position case directly by evaluating every bit string.

For total rank 2s above the minimum, at most 2s positions can differ. The analogous bound is 2s if the total number of zero bits is 2s. With zero differing positions only the central contribution exists. Summing over patterns proves both sets of claimed inequalities.
