# Four interior inequalities above the minimum, at every order

For every caterpillar let γ be the least size of a dominating set, and dₖ the number of size-k dominating sets. For s=1,2,3,4,

    d_(γ+s)² ≥ d_(γ+s−1) d_(γ+s+1).

There is no bound on the tree order, the leaf counts, the gaps or the number of supports. When the tree has at least s pendant leaves in the end-supported spine representation, the inequality is strict at an interior rank. The certificate below reduces any *specified* distance s to finitely many sufficient comparisons. Its verified range here ends at four.

## Grouping two copies by their local totals

Use the [support and gap representation](first-layer.md). Replace each a-leaf support by a binary rank feature per leaf. With the support selected the bits encode the selected leaves. With the support omitted all leaves are selected; give one designated leaf bit zero and the rest bit one, accounting for the one obligatory vertex already removed from the rank. Conditional on the unchanged support status, the two matrices for bit zero and bit one are I and E in one of the two orders, where E=diag(1,0); see the [binary representation](binary-layers.md). A bare gap of length r contributes a feature of rank k equal to its number of selected vertices minus floor(r/3). Its coefficient matrix Gₖ has two endpoint statuses in order (+,−).

Group pairs of configurations by the total rank assigned to each feature in both copies together. At a leaf bit, a local total zero or two fixes both values. A gap with total zero is fixed at rank zero in both copies. Remove the common contributions of the fixed bits from the two target ranks. If the resulting central rank is b, the remaining positive totals form an ordered composition of 2b, with b≤s. A total one can come from either kind of feature; a total larger than one at this stage must come from a gap. For this pattern let Hₖ count paired assignments with rank k in the first copy after subtracting the common fixed contribution. It suffices to prove H_b≥H_(b−1) for every pattern. At b=0 only the central split is possible. If the only mark is a gap, the count for one copy at rank k is uᵀGₖv with independent nonnegative endpoint weight vectors u,v. Its log-concavity follows from the [bare-gap kernel theorem](rank-kernel.md) by the rank-block contraction in the [one-feature argument](first-layer.md#increasing-one-rank).

Each fixed feature matrix is diagonal with first entry at least the second, or is nonnegative and nonincreasing down each column and across each row. The latter property for gap matrices follows by inclusion when either external support is selected. Products remain in the union of these classes. A boundary vector formed with the vector of ones therefore has its first entry at least its second.

Absorb fixed stretches into neighboring marked features of total one, assigning each stretch once. The two matrices M₀,M₁ for such a mark remain in these classes, and likewise for boundary vectors. A stretch between two marked gaps of totals at least two remains as a common bridge M, and a fixed exterior stretch next to such a gap remains as a common exterior vector u. The extreme zero-one levels for nonzero vectors are (1,0),(1,1); for matrices in row-major order they are 1000,1100,1010,1110,1111,1001. Level-set decomposition expresses every allowed vector or matrix as a nonnegative combination of these.

In two copies, a single mark uses each of M₀,M₁ exactly once, so separately expanding them suffices. A common bridge instead uses M⊗M. Expanding its square gives nonnegative combinations of U⊗V+V⊗U for the extreme matrices, including U=V with half the square coefficient. The same polarization applies to a common exterior vector. The checker permits every such pair, which includes every physical bridge.

## Why an arbitrarily long gap has a finite certificate

Fix a marked gap total t≥2. The transfer at allocation k to the first copy is Gₖ⊗Gₜ₋ₖ, for 0≤k≤t. Treat the complete list as one array, so a linear expansion uses the same weights at every k.

For r=3m+b, m≥1 and b∈{0,1,2}, a selection contributing to Gₖ has m+k selected sites. The distances between consecutive selected sites are at most three and the distances to the two end sentinels are at most 2+p and 2+q for endpoint statuses p,q∈{0,1}. Subtract each distance from its cap. The deficits sum to 3k−b+p+q. Thus the entry is the coefficient of that degree in

    (1+z+⋯+z^(1+p))(1+z+⋯+z^(1+q))(1+z+z²)^(m+k−1).

A negative degree gives zero. The coefficient is a polynomial in m of degree at most 3k+2, by the binomial theorem applied to (1+(z+z²))^(m+k−1). This includes small m where some choices vanish. Hence every entry in the entire two-copy array has degree at most D=3t+4. The same bound holds after multiplying by common exterior vectors.

For each remainder b, replace the array P(m) by its forward differences ΔʲP(1), 0≤j≤D. Newton's identity gives P(m)=Σⱼ binom(m−1,j)ΔʲP(1) for every m≥1. The weights are nonnegative and the central comparison is linear in each marked two-copy array. Check r=0,1,2 separately. This reduction requires evaluating no gap beyond length 3(D+1)+2. Dividing each nonzero array by the positive gcd of its entries does not affect the comparison. Each Newton entry is also nonnegative: increasing m by one adds one internal deficit slot in each copy, so its forward difference inserts (1+z+z²)(1+w+w²)−1 into their joint coefficient formula. Iteration inserts a power of this nonnegative polynomial.

## Finite contraction

For each ordered composition of 2b up to reversal, build arrays from its ends. An array Aᵢ has four entries for the pair of statuses at the exposed support and records all ways for the first copy to have excess i in this half. Appending an array of transfer matrices Kⱼ gives the polynomial convolution A'ₖ=Σᵢ Aᵢ Kₖ₋ᵢ. At a single mark K₀=M₀⊗M₁ and K₁=M₁⊗M₀. At a longer marked gap use the simultaneous Newton arrays above. Whole-chain reversal preserves the allowed vector and matrix families, since the six matrix types are closed under transposition and Gₖ is spatially symmetric.

Split at cumulative total b, or at the mark that crosses it. In the latter case attach that gap tensor to one half. If a repeated gap lies on each side of a cut, insert the common bridge as described above. With L,R the resulting boundary arrays, compute

    H_b−H_(b−1) = Σᵢ Lᵢ · (R_(b−i)−R_(b−1−i)).

The right index outside its support gives zero. This accounts for every status and rank allocation exactly. A nonnegative result for every combination implies it for each actual pattern by the expansions. Sum over patterns. For strictness when at least s leaves are available, take a pattern with s common one-bits on different leaves and all other features of total zero. Selecting every support makes it feasible. Only the central split contributes to this pattern.

| Distance b | Pairs of boundary arrays covered, after removal of proportional duplicates |
|---:|---:|
| 1 | 16 |
| 2 | 115,950 |
| 3 | 68,394,108 |
| 4 | 29,615,344,787 |

The single-gap comparisons use the analytic kernel theorem and are additional to this tally. The program can certify many boundary pairs in a single exact bound. It normalizes left vectors and signed right vectors separately by positive ℓ¹ norms, then encloses their scaled coordinates between adjacent integers. For a batch of right vectors take the coordinatewise lower endpoint. The left vectors are nonnegative. For positive components of the right lower endpoint multiply by rounded-down left entries, and for negative components multiply by rounded-up left entries. A nonnegative sum certifies every right vector in the batch for that left vector. Otherwise the batch is split or checked by exact scalar products. Each fixed-width integer multiplication uses an explicit absolute bound; larger computations use Python integers.

Run `uv run --no-project --with numpy python -B fixed_layers.py 4`. The verifier also compares short single-gap coefficients with vertex-word enumeration and reconstructs longer gap tensors from the finite differences beyond the interpolation grid. Direct subset enumeration on eight trees separately checks the binary rank encoding and 1,198 individual conditional central margins. Earlier work on complementary pairs of subsets treats related normalized inequalities on the Boolean lattice. Here gap ranks can exceed one, and the central comparisons are unnormalized. [Kahn and Neiman](https://arxiv.org/abs/0907.0243)
