# Uniform estimates for a bare run

Fix the statuses p,q∈{0,1} of the supports at the ends of a run of r bare vertices. Write Pᵣ(x) for its polynomial by selected size, m=⌊r/3⌋ and Kᵣ(x)=x⁻ᵐPᵣ(x). In omission coordinates write Hᵣ(y)=yʳPᵣ(1/y). The subscripts pq on these polynomials will be used when needed. Set S(θ)=sin²(θ/2). The estimates below use absolute constants in the small-x range and constants depending only on Y in the omission range.

## A rational generating function

Put g(z)=z+z²+z³ and bₚ(z)=1+⋯+z^(1+p). For r≥3 at least one bare vertex is selected. As in the [deficit formula](minimum-layers.md#the-contribution-of-one-long-run), the endpoint gaps range from 2−p and 2−q respectively through 3, and each interior gap ranges from 1 through 3. Summing over the number of selected vertices gives

    Pᵣ(x)=[z^(r−1)] x bₚ(z)b_q(z)/(1−xg(z)).

In particular, when the roots λ of λ³=x(1+λ+λ²) are distinct,

    Pᵣ(x)=Σ_λ λ^(r−p−q) bₚ(λ)b_q(λ)/(3+2λ+λ²).

Indeed the pole at 1/λ contributes the coefficient of z^(r−1) in its simple geometric term. The polynomial quotient has degree at most one. These formulas use the endpoint *statuses*, including an absent endpoint that is already dominated by its leaves.

## Positive tilt near minimum size

Choose a sufficiently small fixed x₀>0. For 0<x≤x₀ let t=x^(1/3) and set

    b(r,x)=min{(r+1)³x, (r+1)t}.

There is a fixed disk |u|<η on which the following estimates hold at ζ=xeᵘ:

* The change from its value at u=0 in log Kᵣ,₁₁(ζ) is at most C b(r,x)|u|.
* The changes in K₁₀/K₁₁ and K₀₀/K₁₁ are at most C min{1,b(r,x)}|u|. The analytic branches and constants are uniform over r.
* For r≥R₀ with a fixed absolute R₀, the conditional run-size characteristic function has modulus at most exp(−c b(r,x)S(θ)) on −π≤θ≤π for all four endpoint choices.

Here is a proof of the analytic estimates. Fix a large constant T. If (r+1)t≤T, the [gap count](minimum-layers.md#the-contribution-of-one-long-run) for u' selections above m, with D=3u'+δ−e, is bounded by [C(r+1)]^D/D! when D≥0, and vanishes otherwise. Here δ=2−(r mod 3), e=2−p−q. K₁₁(0) is comparable to (r+1)^δ. Thus all four K(xeᵘ)/K₁₁(0), and their u derivatives, are uniformly bounded on |u|≤1 by factorial series, with constants depending only on T. Their derivatives are O((r+1)³x) when this last quantity is ≤1, by removing the constant term of each series. The finitely many r<3 satisfy the same bounds directly. At u=0 the ++ quantity is at least one. On a smaller common disk it stays away from zero. These bounds imply the first two estimates in this regime.

For (r+1)t>T use the root formula. The analytic implicit function theorem applied at 1 to F³=1+vF+v²F² gives F(v)=1+v/3+O(v²). The roots at ζ are vF(v) for v=ωt exp(u/3), ω³=1. Call the branch with ω=1 dominant. For |u|≤2η small and x₀ small the other two moduli divided by the dominant modulus are ≤exp(−ct): subtract the real parts of the linear terms in log F, using Re[(1−ω)e^(u/3)]≥c>0. The other prefactors bₚb_q/(3+2λ+λ²) are bounded above and away from zero there. For each pq the root sum is its dominant term times 1+O(exp(−crt)). Increase T so the error has modulus below 1/2 throughout this disk. The endpoint ratios are then bounded analytic functions; division of dominant terms leaves a bounded prefactor times λ^(2−p−q). Cauchy's estimate bounds their derivatives on a smaller disk. In the logarithm of K₁₁ the linear powers of t exp(u/3) combine with ζ⁻ᵐ to give u coefficient (r−2−3m)/3, bounded absolutely. The remaining term (r−2)log F(t exp(u/3)) has derivative O(rt), and the analytic logarithms of the two bounded prefactors have bounded derivatives after shrinking the disk. This gives the asserted O(b) bound.

For the circle estimate, first consider R₀≤r and (r+1)t≤T, increasing R₀ if necessary. Conditional on pq, the first feasible bare size is k₀=⌈(r−p−q)/3⌉. At sizes k₀ and k₀+1 the respective deficit degrees are D₀∈{0,1,2} and D₀+3. Choosing distinct internal slots for unit deficits gives counts at least c(r+1)^D₀ and c(r+1)^(D₀+3). The factorial upper bound starting at k₀ gives total tilted mass ≤C_T x^k₀(r+1)^D₀. Hence the two adjacent probabilities have product at least c_T(r+1)³x. For any integer law with adjacent masses p₀,p₁, the square of its characteristic modulus is at most 1−4p₀p₁S(θ), by expanding it using two independent draws. This proves the desired bound.

For (r+1)t>T, use blocks of length comparable to 1/t, separated by two consecutive bare vertices. For example put L=⌊1/t⌋, split into floor((r+2)/(L+2)) blocks of L free sites separated by pairs, and add the leftover sites to the final block. This gives lengths from L to 2L+1, and at least c rt blocks. Choose x₀ small enough that L−2≥R₀, and T>10. Condition on the bits at all the separating pairs. If both are zero, the neighboring site in each adjacent block is forced selected to dominate the pair. Remove such forced sites and use them as selected boundary vertices. Other pairs already dominate themselves. Conditional on these bits and the forced sites, the blocks are independent and have exactly the same four endpoint models on their remaining sites. Their new lengths differ from their original lengths by at most two. Each block therefore has two adjacent conditional probabilities whose product is bounded below by a fixed positive constant by the preceding bounded-rt estimate. Multiplying their circle bounds and averaging over the separating bits proves the claim. Forced sites only change a phase of modulus one.

## Positive tilt away from minimum size

For any fixed Y<∞, uniformly on 0<y≤Y and a fixed disk |u|<η_Y, the change in log Hᵣ,₁₁(yeᵘ) is O_Y((r+1)y|u|); the changes in the two endpoint ratios are O_Y(y|u|). For r≥30 the conditional omission characteristic function is bounded by exp(−c_Y r y S(θ)).

Indeed the rational generating function gives Hᵣ₊₃=Hᵣ₊₂+yHᵣ₊₁+y²Hᵣ for r≥3. Its companion matrix has first row (1,y,y²) and lower rows (1,0,0),(0,1,0). For real y>0 it is primitive: its directed graph is strongly connected and has a self-loop. It has a positive simple dominant eigenvalue λ, with positive left and right eigenvectors. At zero the simple eigenvalue 1 is separated from the other eigenvalues, both zero. For completeness the resulting uniform estimate is Hᵣ=λʳ(cₚq+O(ρʳ)), ρ<1, on a complex neighborhood of [0,Y]. Locally take the analytic simple-eigenvalue projection and a contour enclosing the other eigenvalues of the matrix divided by λ in a disk of radius less than one. Integrating the resolvent times the rth power of the contour variable bounds the remaining matrix power by O(ρʳ). A finite cover makes the constants uniform. The initial state uses H₃,H₄,H₅, positive at real y, so cₚq>0 there by the eigenvectors. At zero Hᵣ(0)=1 gives cₚq(0)=1. Shrink the neighborhood to keep each prefactor away from zero. The finitely many smaller r have H₁₁>0 on the real interval and obey uniform local estimates directly. Logarithmic differentiation of the dominant power now gives O_Y(r+1) for the derivative in y of log H₁₁, and differentiating the uniformly bounded analytic endpoint ratios gives O_Y(1). Since ζ=yeᵘ varies by O_Y(y|u|), the claims follow.

For damping, use the same separating pairs with nominal block length eight and append any remainder to the final block. Each remaining block has between six and seventeen free bare sites. The words with all of them selected and with exactly one omitted are feasible at every endpoint choice. Their probabilities have product ≥c_Y y, since the total is at most (1+Y)^17 and their unnormalized weights are at least 1 and y respectively. There are at least c r independent blocks after conditioning, proving the circle estimate.
