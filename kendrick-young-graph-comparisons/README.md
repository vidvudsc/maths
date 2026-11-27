# Kendrick’s three Young graph comparisons

At the end of §6, just before §6.1, Kendrick lists three concrete isomorphism tests that the original program could not decide. A Young graph encodes digit strings that reverse when multiplied by a fixed number in a fixed base. Definition 7 preserves every directed edge and both pivot predicates. [Original paper, definitions 3, 5 and 7 and the three pairs on printed p. 25](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kendrick/ken1.pdf)

| First (base, multiplier) | Second | Result |
|---|---|---|
| (173,54) | (337,54) | Isomorphic, 303 vertices each |
| (458,431) | (459,436) | Nonisomorphic, 31 vertices each |
| (471,45) | (159,45) | Isomorphic, 73 vertices each |

The negative case already differs at eight digits. In base 458, multiplying the eight-digit string (1,10,303,84,375,142,15,441) by 431 reverses it. There is no eight-digit reverse multiple for multiplier 436 in base 459. Equivalently, the count of four-edge walks from the starting node ending at an even pivot is one versus zero. The start is the unique node of indegree zero in each graph.

Run `python3 -B check.py` in this folder. For the positive cases the supplied maps were found by refining vertex classes using incoming and outgoing neighbors, then branching on unresolved matches. The verifier does not depend on that search. It enumerates possible low digits directly using the two carry equations, retains reachable nodes that can lead to a pivot, and checks the supplied bijections edge by edge and on both pivot sets. For the negative case it enumerates all four-edge walks on both graphs. These finite certificates answer the three specific questions. Historical priority has not been established.
