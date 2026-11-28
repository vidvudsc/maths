# Two unimodal tree domination polynomials whose modes differ by two after a leaf deletion

**Answer to Burcroff and O'Brien's Question 8.1 in the preprint.** Yes. There is an 11,399-vertex tree with unique dominating-set mode 6,229. Deleting the leaf specified below gives an 11,398-vertex tree with unique mode 6,227. Both sequences are unimodal, including every rank on either side of their peaks. The question allows any maximizing indices, so verifying uniqueness matters. [Original question, Section 8](https://arxiv.org/pdf/2110.00709)

## The tree and the leaf

Start with a vertex h. Give h 1,024 neighbors rᵢ. Each rᵢ has one further neighbor uᵢ, and each uᵢ has nine new leaf neighbors. Join u₁ by 19 further edges to the centers of 19 disjoint stars with six leaves each. This is the smaller tree. Add one new leaf adjacent to h to obtain the larger tree. Removing that particular leaf restores the smaller tree. Both constructions are connected and acyclic, since each step attaches new vertices along a single edge. The smaller order is 1+1,024·11+19·7=11,398.

## Counting every rank

Write x for a selected vertex. In a branch rooted at rᵢ, classify configurations according to whether rᵢ is selected, is omitted but dominated by its child, or is omitted and requires its parent to be selected. Before adjoining the 19 extra stars the three polynomials are

    S = x [x(1+x)^9 + x^9],     D = x(1+x)^9,     U = x^9.

Indeed omitting uᵢ forces every leaf at uᵢ to be selected. Put A=S+D+U and B=S+D. Taking t=1,024, the two polynomials at the hub are

    F = x A^t + B^t − D^t,
    G = x(1+x) A^t + x B^t.

If h is omitted in the smaller tree, each branch must be valid without h and at least one branch must select rᵢ. In the larger tree omitting h instead forces its new leaf to be selected, which already covers h. If h is selected all branches may use all three states. Both u₁ and each added star center are necessarily dominated inside their own stars. Cutting the joining edges therefore leaves independent domination requirements and multiplies each polynomial by [x(1+x)^6+x^6]^19.

The standard-library verifier expands all powers exactly via H (H^t)'=t H' H^t, removing a leading monomial when necessary. Each coefficient division must have zero remainder. It also checks the total and first moment directly by the product rule at x=1. It checks every adjacent pair on each side of the computed peak and finds just one maximizing index for each tree.

A second implementation constructs the edges and uses generic rooted-tree dynamic programming. It counts the three boundary states without using the displayed branch formulas. It evaluates at an integer radix larger than 2 to the power of the tree order and unpacks the result. Every coefficient lies below that radix, since it counts subsets of the vertices. It matched every coefficient of both polynomials, a total of 22,799 exact equalities.

Run from this folder:

```sh
python3 -B certificate.py
python3 -B tree_audit.py
```

The independent audit uses a system installation of GNU MP through Python's standard ctypes module. The first verifier needs only Python. This computational answer has not undergone independent mathematical review.
