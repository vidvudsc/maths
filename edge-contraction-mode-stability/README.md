# An edge contraction can move the mode by two

For a tree T let m(T) be the smallest size that occurs most frequently among its independent sets. Brett Reynolds conjectured that contracting any single edge changes m(T) by at most one. The following tree has unique modes before and after contraction. [Original conjecture](https://github.com/BrettRey/erdos-problem-993/blob/master/paper/main_v2.tex)

Join two hubs by an edge. Attach 180 branches to each hub. Each branch has a root adjacent to the hub and seven leaves adjacent to the root. The tree has 2882 vertices. Contract the edge between the two hubs.

Let x mark an independent set's size. When its hub is absent, a branch contributes A = (1+x)⁷+x, since it permits either an arbitrary set of leaves or the root alone. When the hub is present, only the leaves are available. Splitting according to which hubs are present gives the independence polynomials

    before   A³⁶⁰ + 2x(1+x)¹²⁶⁰ A¹⁸⁰
    after    A³⁶⁰ + x(1+x)²⁵²⁰.

The largest coefficients occur uniquely at degrees **1255** and **1253** respectively. The absolute change is two.

## Reproduce the counterexample

Run these commands from this folder. The first computes every coefficient with Python's standard library. The second builds both labelled trees, performs the edge contraction and computes the independent-set counts by subtree recursion. It uses gmpy2.

```sh
python3 -B twin_coefficients.py
uv run --with gmpy2 python -B twin_hubs.py
```

## A second witness in Lean

Start with a root having 15 children, each with 149 children of its own, each of those with six leaves. Add one extra leaf at the root. Contracting the edge to that leaf takes the tree from 15662 vertices to 15661 and moves the unique mode from 6644 to 6642.

The Lean certificate counts admissible selections in the two explicit rooted trees and checks strict dominance at those degrees. In graph terms, contracting the pendant edge deletes the extra leaf. A labelled-graph implementation checks the same two trees independently. [Lean certificate](DirectWitness.lean) · [Graph calculation](direct_check.py)

```sh
uv run --with gmpy2 python -B direct_check.py
lake update
lake exe cache get Mathlib/Tactic.lean Mathlib/Algebra/Polynomial/Inductions.lean Mathlib/Algebra/Polynomial/Eval/Degree.lean
lake env lean DirectWitness.lean
```
