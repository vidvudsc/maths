"""Finite polynomial certificates for gluing two freely varying broom handles."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

from double_broom import operators
from three_supports import add_shift, ordered


def add(*polys):
    return [sum(p[k] for p in polys if k < len(p)) for k in range(max(map(len, polys)))]


def wedge(f, g):
    out = Counter()
    for i, v in enumerate(f):
        for j, w in enumerate(g):
            out[i, j] += v*w
            out[j, i] -= v*w
    return out


def handle(a, r):
    # Count by selected size, conditional on selecting the last vertex.
    active = [0] + [comb(a, k) for k in range(a + 1)]
    dominated = [0]*a + [1]
    waiting = [0]
    for _ in range(r):
        active, dominated, waiting = [0] + add(active, dominated, waiting), active, dominated
    return active


def handle_minor(a, r):
    # Reverse the comparison about the common order of the two graphs.
    n = a + r + 2
    def reverse(p):
        return (p + [0] * (n+1-len(p)))[::-1]
    return wedge(reverse(handle(a, r+1)), reverse(handle(a, r)))


def kernel(b, i, j):
    p = Counter()
    for u in range(i+1):
        for v in range(j+1):
            for k in range(b+1):
                for l in range(b+1):
                    p[u+v+k, i+j-u-v+l] += comb(b, k)*comb(b, l)
    for u in range(int(i>0), i+1):
        for v in range(int(j>0), j+1):
            for k in range(b+1):
                first, second = u+v+k, 1+i+j-u-v
                p[first, second] += comb(b, k)
                p[second, first] += comb(b, k)
    out = Counter()
    add_shift(out, p, 0, 1)
    add_shift(out, p, 1, 0, -1)
    return out


def certify(make):
    values = [make(n) for n in range(1, 5)]
    mats = []
    for op in operators:
        out = Counter()
        for (e, y, z), c in op.items():
            add_shift(out, values[e], y, z, c)
        assert all(v == -out[j, i] for (i, j), v in out.items())
        mats.append(out)
    if not ordered(mats[0]) or not ordered(mats[3]):
        return False
    if ordered(mats[1]) and ordered(mats[2]):
        return True
    degree = max((max(i, j) for a in mats[1:3] for (i, j), v in a.items() if v),
                 default=0)
    for m in range(degree+3):
        out = Counter()
        for source, length in ((mats[1], m), (mats[2], m-1)):
            for i in range(length+1):
                add_shift(out, source, i, length-i)
        if not ordered(out):
            return False
    return True


if __name__ == "__main__":
    for r in range(3):
        assert certify(lambda a: handle_minor(a, r)), ("handle", r)
    for i, j in combinations_with_replacement(range(3), 2):
        assert certify(lambda b: kernel(b, i, j)), ("gluing", i, j)
    print("The three handle comparisons and six gluing kernels passed.")
