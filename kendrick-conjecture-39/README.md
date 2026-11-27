# Kendrick's Conjecture 39

L. H. Kendrick conjectured that for every integer n ≥ 3 the Young graph with base g=n²−1 and multiplier k=n²−n−1 is isomorphic to Y(8,5). These graphs encode numbers whose digits reverse when the number is multiplied by k. Definition 7 requires a directed graph isomorphism preserving both kinds of pivots. The actual digit labels may vary. [Journal of Integer Sequences 18 (2015), article 15.9.7, §§2–3 and 6.1](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kendrick/ken1.pdf)

## Proof

Put A=n−2, B=n(n−2), C=A+B=k−1. Then 0<A<B<C<k<g, k≤2B and k²−1=gB. A carry pair (a,b) can lead to (c,d) with low digit l and high digit h when

    kl+b = h+gd,      kh+c = l+ga.

All four carries lie in [0,k−1] and the digits lie in [0,g−1]. The special starting state S has carries (0,0) and requires both digits positive. The ordinary state Z=(0,0) allows zero digits. These are Kendrick's two multiplication columns and starting conventions.

**Exhaustion lemma.** Fix a source and one edge to (c₀,d₀) with digits l₀,h₀. Subtract the two column equations from those for any other edge at the same source. Eliminating h−h₀ yields

    c−c₀ = g[k(d−d₀)−B(l−l₀)].

The two carries differ by less than g, so c=c₀. Eliminating l−l₀ then gives d−d₀=B(h−h₀). If 0≤d₀<B, only h−h₀ equal to 0 or 1 can put d in [0,k−1], since k≤2B. Thus only targets (c₀,d₀) and (c₀,d₀+B) are possible. The two equations determine the digits uniquely for each target since k²−1≠0.

**The complete transition table.** In each row the low and high digits shown belong to the first target. Add k to the low digit and 1 to the high digit for the second target. Substituting verifies the two equations. The second substitution also follows from k²−1=gB. All carries and digits are in range for every n≥3, and every first target has d₀<B. At S only the second edge is retained, because the first has two zero digits.

| State | Carries | First target | Second target | Low digit | High digit |
|---|---|---|---|---:|---:|
| S | (0,0), start | Z (excluded) | P | 0 | 0 |
| Z | (0,0) | Z | P | 0 | 0 |
| P | (0,B) | Q | R | A | 0 |
| Q | (A,A) | V | W | 0 | A |
| R | (A,C) | T | U | A | A |
| T | (C,A) | V | W | 1 | k+A |
| U | (C,C) | T | U | A+1 | k+A |
| V | (B,0) | Z | P | 1 | k |
| W | (B,B) | Q | R | A+1 | k |

All nine states are reachable from S. The diagonal ordinary states Z,Q,U,W are the even pivots. The states with an edge to their coordinate reversal are Z,R,U,V, precisely the odd pivots. Every state can reach a pivot, so Kendrick's pruning rule deletes none. The lemma excludes any other reachable states. Identifying each named state with the state of the same name at n=3 preserves all 17 edges and both pivot sets. At n=3 the parameters are g=8 and k=5. This proves Conjecture 39. ∎

## Reproduction and scope

In an environment with SymPy installed, run `python3 verify.py`. It checks the table as polynomial identities over the integers. For each digit and carry bound it substitutes n=t+3 and checks that the polynomial difference has nonnegative coefficients. This suffices for all t≥0. It also checks reachability and the pivot conditions on the resulting finite graph.

With Elan installed, run `lake update`, `lake exe cache get Mathlib/Tactic.lean`, then `lake env lean Exhaustion.lean`. Lean checks the exhaustion lemma directly from the two column equations. The full graph isomorphism follows in the written proof with the symbolic table check. Independent peer review and historical priority remain outstanding.
