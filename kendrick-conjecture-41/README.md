# Kendrick’s Conjecture 41

For every integer n ≥ 2, the Young graph Y(17+30n,14+25n) is isomorphic to Y(36,10). The two entries of Y are the base and multiplier for the digit-reversal problem. The isomorphism must preserve directed edges and the even and odd pivot predicates. Kendrick specified this notion in Definition 7 and stated Conjecture 41 in §6.1. [L. H. Kendrick, *Young Graphs: 1089 et al*, Journal of Integer Sequences 18 (2015), 15.9.7](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kendrick/ken1.pdf)

## Proof

Write t=n−2, g=77+30t and k=64+25t. For a directed transition from carry pair (a,b) to (c,d), the low and high digits l,h satisfy

    kl+b=h+gd,     kh+c=l+ga.

The carries are between 0 and k−1, and both digits are between 0 and g−1. From the special starting state S both digits must be positive. The ordinary zero-carry state Z also has coordinates (0,0) but allows a zero digit. These are the rules in Kendrick’s §2.2.

Since 5g=6k+1, the integer parameters u=5l−6d and v=5h−6a satisfy

    ku=5h+d−5b,     kv=5l+a−5c.

Both right sides are at least −5(k−1) and at most 5(g−1)+(k−1)=7k−5. Consequently −4 ≤ u,v ≤ 6. For a specified source and a specified pair u,v, the only possible transition has

    H=6a+v,       d=ku−H+5b,
    L=6d+u,       C=L+a−kv,
    h=H/5,        l=L/5,        c=C/5.

Conversely these formulas imply the original two column equations whenever the divisions and bounds are valid, by substituting 5g=6k+1. There are only 121 candidate pairs per source, independent of n.

For example, at the starting state (a,b)=(0,0), the digit condition gives 5h=v. Since h is positive and v≤6, we have v=5 and h=1. Now d=ku−5 must lie between 0 and k−1, forcing u=1 and d=k−5. Substitution gives l=71+30t and c=7+5t. Thus every graph in the family begins with exactly one edge, to P.

The table gives the complete correspondence. A prime on a state name denotes reversal of its two coordinates. The last column supplies the allowed (u,v) in the same order as the successors. S and Z remain distinct on both sides.

| State | Family carries | Base-36 carries | Successors | (u,v) |
|---|---|---|---|---|
| S | (0,0) | (0,0) | P | (1,5) |
| Z | (0,0) | (0,0) | Z, P | (0,0), (1,5) |
| P | (7+5t,59+25t) | (9,8) | Q | (−3,3) |
| Q | (32+10t,58+20t) | (1,4) | R | (−1,3) |
| R | (5+5t,31+15t) | (5,8) | T | (−1,5) |
| T | (4,56+20t) | (1,0) | T′, M | (−4,−4), (−3,1) |
| M | (63+25t,63+25t) | (9,9) | T′, M | (1,−3), (2,2) |
| T′ | reverse of T | reverse of T | R′ | (5,−1) |
| R′ | reverse of R | reverse of R | Q′ | (3,−1) |
| Q′ | reverse of Q | reverse of Q | P′ | (3,−3) |
| P′ | reverse of P | reverse of P | Z, P | (5,1), (6,6) |

Here is how to verify the finite table over the infinite parameter range. For a fixed row and fixed u,v, each of H,L,C,d is affine in t. The slopes of H,L,C are multiples of 5, so their divisibility by 5 is constant. Express each remaining digit and carry bound as a margin that must be nonnegative. A negative intercept with nonpositive slope rules out the candidate throughout t≥0. In every row these tests suffice: each surviving candidate has nonnegative intercept and slope in every margin and gives exactly its listed target. The standard-library checker verifies all these assertions with integer arithmetic. It checks the base-36 column separately by trying all 36 possible low digits and reconstructing the other digit and both outgoing carries.

All eleven states are reachable from S. The even pivots (ordinary states with equal coordinates) are Z and M. The odd pivots (ordinary states with an edge to their reversal) are Z, M, T and P′. Every state can reach Z. Thus the pruning rule in Definition 5 retains the whole table. The correspondence by state name is a bijection preserving all fifteen directed edges and both pivot predicates, proving the conjecture. ∎

## Reproducing the checks

Run `python3 verify.py` from this directory with assertions enabled for the symbolic table check and independent base-36 enumeration. The checks at individual family parameters supplement the all-parameter argument.

With Lean's `elan` toolchain manager installed, run the following from this directory.

```sh
lake update
lake exe cache get Mathlib.Tactic
lake env lean Graph.lean
```

The toolchain and mathlib revision are pinned. In `Graph.lean`, `exhaustive` proves that every permitted pair of digits from a named state ends at a listed successor. The converse `realized` supplies digits for each listed edge. The final theorem `Kendrick41.conjecture41` constructs the bijection after pruning and proves that it preserves directed edges and both pivot predicates in both directions. The last command also prints the axioms used by that theorem.

Lean 4.19.0 accepted the file and reported `[propext, Classical.choice, Quot.sound]`. The Python checker returned 11 states and 15 directed edges.

No prior solution was located by searching for the conjecture number, the base-36 target and the parameter formulas. Priority and independent peer review remain unverified.
