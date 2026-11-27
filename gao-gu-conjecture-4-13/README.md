# A counterexample to Gao–Gu Conjecture 4.13

At **n = 785** the conjecture predicts that the plane Morse link number has 5-adic valuation 8. Its valuation is **9**. This contradicts the statement as printed on page 26 of [Gao and Gu, *Arithmetic of weighted Catalan numbers*](https://arxiv.org/pdf/1908.03914#page=26). Priority has not been established. This is a separate statement from Conjecture 4.12 in the same paper.

For odd n≥5 the asserted valuation is 3+v₅(n−α), where the prescribed 5-adic integer α ends in the six base-five digits 111120. Thus α≡3910 modulo 5⁶. Since 785−3910=−3125=−5⁵, the predicted valuation is exactly 8 regardless of any higher digits of α.

The number Lₙ counts weighted Dyck paths of length 2n. An upward step from height h has weight (2h+1)², a downward step has weight one, and the weight of a path is the product of its step weights. Two exact computations give

    L₇₈₅ ≡ 7,812,500 = 4 × 5⁹ (mod 5¹⁰).

The first computation sums the weights of all such walks by length and final height using unrestricted integers. It starts with one empty walk. At height h, incoming up-steps contribute (2h−1)² times the preceding count at h−1, and incoming down-steps contribute the preceding count at h+1. Heights that cannot return to zero in the steps remaining contribute nothing.

The second computation uses the first-return decomposition. Excursions based at height h have generating series Fₕ=1/(1−(2h+1)²xFₕ₊₁), where x counts pairs of steps. A path reaching height H includes an upward step from every height below H, so its weight is divisible by the product of those H mandatory weights. Once this product vanishes modulo 5¹⁰, paths reaching H can be discarded. Set Fₕ=1 at h=H−1, build the finite continued fraction by polynomial arithmetic, and extract coefficient 785 by formal division. This computes the same residue without forming the large exact path counts.

Run `python3 -B verify.py` from this directory. The script checks the two residues against each other and computes the actual valuation from the full integer. [Verifier](verify.py)

## Infinitely many failures

For every integer k ≥ 0, the conjecture predicts exponent 8 at n = 785 + 156250k, and the actual exponent is 9. The witness 785 is the smallest admissible index at which the formula fails. The Python verifier checks each index from 4 through 784 and also checks the next witness, 157035, by the continued fraction.

To prove the family, keep the counts of walks ending at each height from 0 through 17, reduced modulo 5¹⁰. At height 18 the unrestricted count is always zero modulo 5¹⁰. In reaching that height a walk has accumulated, among others, the factors 5², 15², 25² and 35². Their product supplies ten factors of five. Thus the vector of 18 residues determines the next vector exactly, including the boundary at height 17.

Starting at the empty walk, take 1570 steps to obtain the state at index 785. After another 312500 steps the entire vector is equal to that state. Induction now gives the same height-zero residue, 4 × 5⁹, at every index in the family. All these indices are odd and agree with 785 modulo 5⁶, so the paper's prediction is also constant throughout the family.

[The Lean proof](Counterexamples.lean) starts from the unrestricted integer walk recurrence, proves the boundary divisibility and the validity of the finite transition, and proves the two divisibility conclusions for every k. It uses Lean's `native_decide` for the initial residue and the finite state equality, which rely on Lean's native compiler. Check it with Lean 4.33.1 and its standard library:

```sh
lean +leanprover/lean4:v4.33.1 Counterexamples.lean
```
