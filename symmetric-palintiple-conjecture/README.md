# Holt's symmetric palintiple conjecture

A base-b palintiple equals n times its digit reversal, with 1 < n < b and neither end digit zero. For example 8712 = 4 × 2178. Multiplying from the units column, the incoming carries are 0, 3, 3, 0. Holt's Conjecture 1 says that whenever this list is symmetric, every carry is divisible by n−1. Holt's later paper also identifies the implication from symmetry to divisibility of the base by n+1 as open. The search for prior work did not establish priority for the argument below. [Conjecture 1 and carry equations](https://arxiv.org/pdf/1410.2356) · [Holt, *Integers* 16 (2016), §7](https://math.colgate.edu/~integers/q27/q27.pdf)

## Proof

Write the digits as d₀ through dₖ, least significant first, and write cⱼ for the carry entering column j. Set the carries outside 0 through k to zero. There is no initial or final carry, and symmetry gives cₖ = c₀ = 0. The column rule is

    n dₖ₋ⱼ + cⱼ = dⱼ + b cⱼ₊₁.

Apply the same equation to the opposite column and eliminate its digit. Since the incoming carries are symmetric, the result is

    (n²−1)dⱼ = b cⱼ₊₁ − (n+1)cⱼ + nb cⱼ₋₁.

Put C(x) = Σ cⱼ xʲ, D(x) = Σ dⱼ xʲ and F(x) = b − (n+1)x + nb x². The last equation, including the end columns, gives F C = (n²−1)x D. The constant coefficient on the left vanishes because c₀=0, and the possible extra highest coefficient vanishes because cₖ=0.

The **content** of an integer polynomial is the nonnegative gcd of its coefficients. Gauss's lemma gives cont(F C) = cont(F) cont(C). Every coefficient of F C is divisible by (n−1)(n+1), and cont(F) divides its middle coefficient −(n+1). Thus

    (n−1)(n+1) divides cont(F) cont(C), which divides (n+1) cont(C).

Cancel n+1. Then n−1 divides cont(C), hence every carry. Since a multiplication carry lies between 0 and n−1, its only possibilities are 0 and n−1.

At the units column (n²−1)d₀ = b c₁. The nonzero digit forces c₁ = n−1, giving b = (n+1)d₀. In particular n+1 divides the base.

## Verification

The Lean theorem `symmetric_carries` starts with the individual schoolbook column equations, the zero boundary conditions, and symmetry. It proves divisibility at every index. The theorem `base_eq` additionally uses the nonzero units digit and bounds on the first carry to derive the exact base identity. Both passed Lean 4.19.0 with only the standard axioms for propositional extensionality, classical choice and quotients. The correspondence between ordinary base-b multiplication and the input column rule is the usual place-value interpretation used in Holt's paper.

With Elan installed, run these commands from this folder.

```sh
lake update
lake exe cache get Mathlib/Tactic.lean Mathlib/RingTheory/Polynomial/Content.lean
lake env lean SymmetricCarries.lean
```
