# Leaf deletion in short-legged spiders

**Proposed theorem.** For any spider all of whose legs have length at most three, deleting a leaf produces two unimodal domination sequences with a pair of modes at distance at most one. The integers counting the three kinds of legs are unrestricted. This is Burcroff and O'Brien's Conjecture 2.7 in the journal version and 3.7 in the preprint. Their reduction then gives unimodality of the domination sequence of every spider, including spiders with arbitrarily long legs. [Published paper](https://doi.org/10.1016/j.disc.2023.113508) · [Preprint, Section 3](https://arxiv.org/pdf/2110.00709)

The proof below is computer-assisted. It gives its own unimodality argument. Wang also gives a proof of the stronger individual log-concavity property. [Wang's manuscript](https://www.researchgate.net/publication/405734171_Log-concavity_of_domination_polynomials_for_spiders_with_legs_of_length_at_most_three)

## 1. Omission counts

Let a,b,c count legs of lengths one, two and three. The order is N=1+a+2b+3c. Reverse the usual domination counts so k counts omissions. Set s=a+c, A=a+c, B=b+c and m=A+B. The [elementary center-status enumeration](README.md#exact-counting-formula) gives the physical polynomial

    F=C+xS−Z,  C=(1+x)^A(1+2x)^B,
    S=(1+2x)^b(1+3x+x²)^c,   Z=1_{a=0} x^(1+b+c)(1+x)^c.

Write F⁺=C+xS for the artificial polynomial. Passing from b to b+1 multiplies F⁺ by 1+2x. If a=0 and b≥5c+4, F and F⁺ have the same modes, and F is unimodal whenever F⁺ is. Indeed in selected-size order, after removing the common shift x^(b+c), the artificial polynomial is (2+x)^b times a nonnegative polynomial with constant term one, and the correction subtracts (1+x)^c. For j≤c the (j+1)st coefficient of (2+x)^b is at least twice the jth. The same holds after multiplication, by termwise comparison. Each increase is at least 2^b>2^c up through rank c+1, so the correction preserves strict increase there and leaves all later ranks intact.

## 2. Unimodality

Multiplication by 1+2x preserves unimodality. The first differences of the product are the convolution of the old first differences with (1,2), and one sign change from positive to negative stays at most one. Thus it suffices to handle all artificial bases b=0 and, when a=0, physical rows up through b=5c+4. For s<200, the verifier checks all 20,100 artificial bases and 100,500 corrected rows directly. It builds the coefficient arrays by multiplying out the positive factors and subtracting the stated binomial correction.

Take s≥200. In the remaining cases m≤7s+4. Write R_k=C_(k+1)/C_k for 0≤k<m. Newton's inequalities for the real-rooted C give R_(k−1)/R_k≥1+4/m for 0<k<m, using (1+1/k)(1+1/(m−k))≥1+4/m. Thus at most one ratio lies in [1−1/m,1+1/m]. The elementary symmetric coefficient extension count for C, whose linear weights lie between one and two, gives

    (m−k)/(k+1) ≤ R_k ≤ 2(m−k)/(k+1).

For 1/2≤R_k≤2 take t=1/R_k. Log-concavity makes C_k t^k a largest coefficient of C(tx), hence at least C(t)/(m+1). Each perturbing coefficient at k or k+1 is bounded by its tilted total divided by t^k or t^(k+1). On this tilt interval,

    S(t)/C(t) = (1+t)^(−a) [(1+3t+t²)/(1+3t+2t²)]^c ≤ (11/12)^s,
    Z(t)/(t C(t)) ≤ (2/5)^s.

The second ratio is zero unless a=0. In that case it equals [t/(1+2t)]^(b+c). Consequently the difference between F_(k+1)−F_k and C_(k+1)−C_k has absolute value at most 3(m+1)C_k[(11/12)^s+(2/5)^s], strictly less than C_k/m. The bound also holds for F⁺. The last strict inequality is checked rationally at s=200, m=7s+4. After this point the product of the quadratic bound and either exponential decreases.

If R_k>2, C_(k+1)−C_k>C_k. Also S_(k−1)≤C_(k−1)≤C_k when k≥1, by coefficientwise comparison and log-concavity. For a=0 the upper extension-count bound gives k<(m−1)/2<b+c, so Z_(k+1)=0. This gives strict increase, also at k=0 using zero extension.

If R_k<1/2, then k>(2m−1)/3>2b/3+c+1 for s≥200. The polynomial S is a product of positive linear factors (the two quadratic weights are (3±√5)/2). Its normalized counts describe a sum of independent Bernoulli variables with mean 2b/3+c. Darroch's mode theorem puts all modes within one of that mean. Thus S_k≤S_(k−1). The same conclusion applies past the end of C if its shifted companion still has a term. For a physical row with a=0, Z is nondecreasing up to the middle of the physical ranks, as its binomial part has center 1+b+3c/2. From k≥(N−1)/2 the physical counts are nonincreasing independently: valid omission sets form a down-set and (k+1)F_(k+1)≤(N−k)F_k. These observations give decrease or equality throughout the high-ratio-index tail. The artificial row has no subtraction. [Darroch, *On the Distribution of the Number of Successes in Independent Trials*](https://doi.org/10.1214/aoms/1177703287)

All differences now have the sign of R_k−1 except possibly one in its transition interval, with possible harmless terminal equalities. The ratios are decreasing. This proves unimodality for all cases, including a further arbitrary number of two-edge legs by the initial convolution argument.

## 3. A narrow window for every mode when s≥80

Define

    μ=A/2+2B/3,     v=A/4+2B/9,     β=B/(27v),     T=μ+β.
    L=ceil(T−11/20),                  H=floor(T+11/20).

We show that every physical omission mode lies between L and H. By unimodality it suffices to show strict increase at k=L−1 and strict decrease at k=H. Put d=k+1/2−μ. At the first index d<β−1/20, and at the second d>β+1/20. In both cases |d|≤5/4 since 0≤β≤1/6.

For 80≤m≤399 the verifier checks the two central differences exactly for every A,B of that sum. Each desired difference, divided by C(1), exceeds (5/6)^80+3^(−80). The absent-center term xS has total at most C(1)(5/6)^s. If Z occurs, its total is C(1)3^(−(b+c)), with b+c≥s. The absolute difference of two coefficients from a nonnegative row is at most its total. Thus these strict signs transfer to F. There are 76,960 center-polynomial pairs (A,B) in this calculation.

For m≥400, write p_k=C_k/C(1) and let J=√(2π) v^(3/2). We claim

    |J (p_(k+1)−p_k) − (β−d)| < 39/1000         for |d|≤5/4.         (1)

Here is a derivation with explicit errors. For a Bernoulli variable of variance q, the characteristic function has modulus (1−u)^(1/2), with u=4q sin²(θ/2). Write the product characteristic function on [0,π] as M(θ) exp(iμθ+iψ(θ)). The centered phase is zero for the fair factors. For a factor with success probability 2/3 its derivative after centering is u/[6(1−u)], by differentiating its argument. Write v₂=2B/9. For 0≤θ≤3/4 these facts imply

    exp(−vθ²/2−vθ⁴/30) ≤ M(θ) ≤ exp(−vθ²/2),
    0 ≤ ψ(θ) ≤ vθ³/15,       |ψ(θ)−v₂θ³/18| ≤ (9/1000) vθ⁵.

For the modulus use q(θ²−θ⁴/12)≤u≤q(θ²−θ⁴/12+θ⁶/360), together with u+u²/2≤−log(1−u)≤u+u²/[2(1−u)] and 2/9≤q≤1/4. For the phase integrate its derivative, using q=2/9 and |u/(1−u)−qθ²|≤qθ⁴ max(1/12,q/(1−qθ²)). The rational endpoint estimates are included in the verifier.

Fourier inversion integrates −2 M(θ) sin(θ/2) sin(dθ−ψ(θ)) with multiplier J/π. Replace 2 sin(θ/2) by θ, the second sine by its argument, ψ by v₂θ³/18, and M by exp(−vθ²/2), in that order. The extended Gaussian integral is −d+v₂/(6v)=β−d. Under normalization (J/π) the even Gaussian moment of degree 2j over the positive half-line is (2j−1)!! v^(1−j). With D=5/4, the four errors over [0,3/4] are at most the following constants divided by v:

    (3D+1)/24,
    (3D³+45D²/15+315D/225+945/3375)/6,
    15·9/1000,
    (15D+105/18)/30.

These follow respectively from |sin y−y|≤|y|³/6, |dθ−ψ|≤θ(D+vθ²/15), the phase remainder, and the amplitude remainder. Beyond 3/4 the product modulus is at most exp(−v/4), by monotonicity and 2sin²(3/8)>1/4. The original tail is bounded by 6v^(3/2) exp(−v/4). In the Gaussian tail put t=θ√v and bound exp(−t²/2) by exp(−9v/64)exp(−t²/4); its contribution is less than 6 exp(−9v/64). The two tails total less than 1/1000 for v≥800/9. The rational arithmetic check uses a partial positive Taylor sum for each exponential denominator. This proves (1).

We bound the additional normalized differences from xS and Z. Put ρ=S(1)/C(1)≤(5/6)^s. If b<m/4, then v≤m/4≤2s/3 and the trivial bound ρJ is smaller than 1/250. If b≥m/4, put v_b=2b/9. In the normalized characteristic function of xS the quadratic factors have zero centered phase: on the unit circle 1+3z+z² equals z(3+2cos θ). The mean is μ_O=1+2b/3+c. The b binomial factors give modulus ≤exp(−wθ²/2) with w=4v_b/π², by sin(θ/2)≥θ/π. Their centered phase obeys 0≤ψ_b≤v_b θ³/2 on [0,π], by the preceding derivative formula and 1−u≥1/9. In the difference integral use |2sin(θ/2)|≤θ and |sin y|≤|y| and extend the Gaussian bound. The absolute scaled contribution is at most

    ρ(v/w)^(3/2) [ |k+1/2−μ_O|+3v_b/(2w) ] ≤ 40ρ(s/2+25/4) < 1/500.

Here v/v_b≤9/2 and |μ−μ_O|≤s/2+1. Both exponential bounds attain their worst upper estimate at s=80 or earlier. Finally, if Z is present, b+c≥m/2≥200 and J Z(1)/C(1)≤3(b+c)²3^(−(b+c))<1/1000. Thus the total error in (1) after adding the perturbations is smaller than 1/20. The two needed differences have the claimed strict signs.

When the larger spider has s>80, the smaller one still has s≥80. Deleting a length-one or length-three leaf decreases A by one and leaves B fixed. Deleting a length-two leaf increases A by one and decreases B by one. The decrease in μ is therefore either 1/2 or 1/6. The change in β=(1/6)v₂/v has magnitude at most (1/4+2/9)/(6 min v)<1/100, by changing its two variance contributions separately, since both totals have m≥80. Thus the larger T minus the smaller T lies strictly between 1/10 and 9/10. Each omission mode is within 11/20 of its T. Subtract the two intervals: the integer difference between any larger and smaller omission modes is either zero or one. Reversing to selected sizes gives either one or zero.

## 4. Arbitrarily many two-edge legs for s≤80

For each (a,c) and each legal deletion type compare the two artificial omission rows f (larger spider) and g (smaller). The b parameter has minimum zero, or one for deleting a length-two leaf. At a base no more than eight steps above its minimum, the checker verifies log-concavity of both rows and the adjacent inequalities

    f_(k+1)g_k≥f_k g_(k+1),     f_k g_k≥f_(k+1)g_(k−1).

These describe the likelihood-ratio ordering of g,f,xg. All rows begin at omission zero before the shift. Their degrees have the required order, as also follows from the endpoint inequalities and interval support (the implementation checks the degrees explicitly). Thus all two-column minors of each consecutive pair are nonnegative. Multiplying both polynomials by any power of 1+2x preserves the minors by the order-two Cauchy–Binet formula for the log-concave Toeplitz kernel. It follows that the smallest maximizing indices are ordered, so the smallest omission modes of g and f differ by zero or one. Section 1 transfers the modes to any corrected physical rows once b, or the corresponding smaller number of two-edge legs, meets its cutoff. All earlier uncovered cases are checked directly with the physical counts, preserving tied maxima. This handles 9,800 infinite families and 49,086 finite boundary comparisons.

One family fails the stronger likelihood-ratio condition. It compares (a,b,c)=(2,b,0) with (3,b−1,0), b≥1. The omission polynomials share (1+2x)^(b−1), multiplying the respective fixed polynomials (1,5,7,2) and (1,4,3,1) in increasing coefficient order. For b=3t+r, 0≤r<3, use the shared coefficient at index 2t as a positive reference. At index 2t+h, the contribution of fixed degree j is its coefficient times

    2^d (3t+r−1−2t) falling d / (2t+1) rising d     when d=h−j≥0,

and the reciprocal product for a downward shift when d<0. For each residue take h to be the smallest maximizing index at t=10 minus 20, for each polynomial separately. Test the two inequalities at h−1 and h for every t≥10 by clearing the shared denominator 2^10 times the products of (2t+i)(t+r−1+i) for i=1,…,10. Each shift used has |d|≤10. The cleared expressions are polynomials of degree at most 20, since numerator and denominator in each shift have equal degree. Their Newton forward differences at t=10 through that degree are nonnegative. Hence the tested h is a mode for every t≥10 by unimodality, and the two offsets give the required distance. All b<30 are checked directly. This finishes the comparison in every case.

## Reproduction

From this folder run standard Python 3 with assertions enabled.

```sh
python3 -B verify.py
python3 -B unimodality.py
python3 -B central_window.py
python3 -B small_profile.py
python3 -B boundary_audit.py
```

The elementary counter was also checked directly on vertex subsets for 147 graphs. A separate rooted-tree recurrence matched all coefficients of 40 additional spiders at the parameter boundaries, including cases beyond 400 legs. The numerical parts of the proof use exact integer or rational arithmetic, including the Fourier error constants. The analytic derivations and the complete argument have not undergone independent mathematical review.
