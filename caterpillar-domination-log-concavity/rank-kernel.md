# An exact order property for a bare stretch at every finite length

The asymptotic proof leaves a finite-size question. The following local inequality works at each size and includes both endpoint choices and all rank offsets.

Let fₚq(k) count size-k selections of the r bare sites which dominate those sites when their two external neighbors have statuses p,q∈{0,1}. On rows (i,p) put (i,1) before (i,0), then advance to i+1. On columns (j,q) put (j,0) before (j,1), then advance to j+1. All rank indices may be integers. The matrix

    K[(i,p),(j,q)] = fₚq(j−i)

has all its ordered two-by-two minors nonnegative.

**Proof.** Write Uₐ(z)=z+⋯+zᵃ, and U=U₃. For k≥1 use the actual external neighbor positions 0,r+1 as sentinels. The distance to the first selected site is at most 2+p, the distance from the last selection to the right sentinel is at most 2+q, and the k−1 interior distances are at most three. Thus fₚq(k)=[z^(r+1)] U₂₊ₚ U₂₊q U^(k−1).

For ordered rows (i,p),(i',p') and columns (j,q),(j',q'), suppose j−i'≥1. In the four entries take the common middle factor U^(j−i'−1). The two factors on the left (in row order) are U₂₊ₚ U^(i'−i) and U₂₊ₚ'. Their distributions by degree decrease in likelihood-ratio order. Indeed at fixed i the order is U₃ then U₂. At the transition to the next rank one compares U₂U with U₃; the former is a sum of positive shifts of U₃, each above U₃ in likelihood-ratio order by log-concavity. Adding common factors U preserves the order by order-two Toeplitz minors. Chaining these comparisons proves the claim for nonconsecutive rows as well. The right factors (in column order) are U₂₊q and U₂₊q' U^(j'−j), ordered increasingly by the same argument.

The matrix indexed by the two partial degrees a,b with entries [z^(r+1−a−b)] U^(j−i'−1) has nonpositive ordered two-by-two minors in increasing a,b. This is a Toeplitz matrix of an interval-supported log-concave sequence with one index reversed; the zero power is the point mass at zero. The matrices of the two left and right factor distributions have, respectively, nonpositive and nonnegative ordered minors. Multiplying these three matrices recovers the four counts. Order-two Cauchy–Binet gives nonnegative minors for their product. Finite support suffices for every multiplication.

If j−i'<0 the lower left entry vanishes. If j−i'=0 and r≥3 it vanishes as well: the two external sites alone cannot dominate a run of three or more. For r=0,1,2 the remaining comparisons are finite. A possibly negative determinant must have both off-diagonal entries positive, hence 0≤j−i'≤j'−i≤r. Translate i to zero and test the rank indices in [0,r]. The accompanying exact verifier includes this enumeration.

The status of the right endpoint is ordered oppositely from the status of the left endpoint. A support sitting between two bare stretches also contributes different rank polynomials when selected and omitted. Thus the proposition gives an exact local matrix inequality; direct multiplication across supports still requires a separate argument.
