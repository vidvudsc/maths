"""Finite checks for iterating the handle argument along a longer spine."""
from collections import Counter
from itertools import product
from math import comb

from gluing import add, certify


def responses(a, t, waiting_allowed):
    # Input A is allowed when the new support is selected; input B when it is absent.
    active = [comb(a, k) for k in range(a+1)] if waiting_allowed else [0]
    dominated = [0] if waiting_allowed else [0, 1]
    waiting = [0]
    for _ in range(t):
        active, dominated, waiting = add(active, dominated, waiting), [0]+active, [0]+dominated
    return active


def kernel(a, t, template):
    f = [responses(a, t+1, flag) for flag in (True, False)]
    g = [[0]+responses(a, t, flag) for flag in (True, False)]
    # Each tuple gives (first input, second input, allowed y powers, homogeneous degree).
    if template == "BB":
        terms = [(1, 1, range(1), 0)]
    elif template == "AA":
        terms = [(0, 0, range(1), 0)]
    else:
        d = template
        low = int(d > 0)
        terms = [(0, 0, range(d+1), d), (0, 1, range(low, d+1), d),
                 (1, 0, range(d-low+1), d)]
    out = Counter()
    for u, v, powers, d in terms:
        for p in powers:
            for i, count in enumerate(f[u]):
                for j, weight in enumerate(g[v]):
                    first, second = i+p, j+d-p
                    out[first, second] += count*weight
                    out[second, first] -= count*weight
    return out


if __name__ == "__main__":
    for t, template in product(range(3), ("AA", "BB", 0, 1, 2)):
        # The leaf-count lemma starts at a=3 by translating its original base by two.
        assert certify(lambda n: kernel(n+2, t, template)), (t, template)
    print("All 15 comparisons for an internal support with at least three leaves passed.")
