"""Exact two-copy polynomial certificates for successive support and bare-run transfers."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb

from double_broom import operators
from gluing import add
from three_supports import add_shift, ordered

TEMPLATES = ("AA", "BB", 0, 1, 2)


def multiply(first, second):
    result = [0]*(len(first)+len(second)-1)
    for i, x in enumerate(first):
        for j, y in enumerate(second):
            result[i+j] += x*y
    return result


def side(a, length, allowed, dominated):
    active = multiply(allowed, [comb(a, k) for k in range(a+1)])
    good, waiting = [0]+dominated, [0]
    for _ in range(length):
        active, good, waiting = add(active, good, waiting), [0]+active, [0]+good
    good = add(active, good)
    return add(good, waiting), good, waiting, active


def response(leaves, gaps, which, active_order):
    values = []
    for allowed, good in (([1], [0]), ([0], [1])):
        for a, length in zip(leaves[:-1], gaps[:-1]):
            allowed, good, _, _ = side(a, length, allowed, good)
        a, length = leaves[-1], gaps[-1]
        total, ready, waiting, active = side(a, length, allowed, good)
        if active_order:
            later = side(a, length+1, allowed, good)[3]
            values.append((later, [0]+active))
        else:
            values.append(((ready, total), (total, [0]+ready), (total, waiting),
                           (waiting, [0,0]+total), (waiting, [0]+waiting))[which])
    return tuple(values)


def kernel(data, template):
    f, g = zip(*data)
    if template in ("AA", "BB"):
        idx = int(template == "BB")
        terms = [(idx, idx, [0])]
        degree = 0
    else:
        degree = template
        shift = int(degree > 0)
        terms = [(0, 0, range(degree+1)), (0, 1, range(shift, degree+1)),
                 (1, 0, range(degree-shift+1))]
    out = Counter()
    for u, v, powers in terms:
        for t in powers:
            for i, a in enumerate(f[u]):
                for j, b in enumerate(g[v]):
                    p, q = i+t, j+degree-t
                    out[p,q] += a*b
                    out[q,p] -= a*b
    return out


def sum_h(polys, degree):
    out = Counter()
    for offset, poly in enumerate(polys):
        h = degree-offset
        for i in range(h+1):
            add_shift(out, poly, i, h-i)
    return out


def cutoff(polys):
    return max((max(i, j) for p in polys for (i, j), v in p.items() if v), default=0) + len(polys) + 1


def strip(first, second):
    if ordered(first) and ordered(second):
        return True
    polys = (first, second)
    return all(ordered(sum_h(polys, m)) for m in range(cutoff(polys)+1))


def double_strip(a, b, c, d):
    if not strip(a, b) or not strip(a, c):
        return False
    mixed = b.copy()
    mixed.update(c)
    polys = (a, mixed, d)
    limit = cutoff(polys)
    for degree in range(2, limit+1):
        if ordered(sum_h(polys, degree)):
            continue
        if degree == limit:
            return False
        for m in range(1, degree):
            n = degree-m
            left = sum_h((a, c), n)
            right = sum_h((b, d), n)
            if not ordered(sum_h((left, right), m)):
                return False
    return True


def universal(gaps, which, template, bases, vary, active_order=False):
    @cache
    def build(leaves):
        return kernel(response(leaves, gaps, which, active_order), template)

    @cache
    def transformed(indices, leaves):
        if not indices:
            return build(leaves)
        depth = len(indices)-1
        out = Counter()
        for (advance, y, z), coeff in operators[indices[-1]].items():
            inc = list(leaves)
            inc[vary[depth]] += advance
            add_shift(out, transformed(indices[:-1], tuple(inc)), y, z, coeff)
        return out

    def get(*indices):
        return transformed(indices, bases)
    if not vary:
        return ordered(get())
    if len(vary) == 1:
        return ordered(get(0)) and ordered(get(3)) and strip(get(1), get(2))
    if len(vary) != 2:
        raise ValueError("at most two varying supports")
    for i in (0, 3):
        for j in (0, 3):
            if not ordered(get(i, j)):
                return False
        if not strip(get(i, 1), get(i, 2)) or not strip(get(1, i), get(2, i)):
            return False
    return double_strip(get(1, 1), get(2, 1), get(1, 2), get(2, 2))


def certify_blocks():
    count = 0
    for first in (1, 3, 6):
        for length in range(3):
            for template in TEMPLATES:
                assert universal((first, length), 0, template, (1,1), (0,1), True)
                count += 1
        for second in (2, 3):
            for which, template in product(range(5), TEMPLATES):
                assert universal((first, second), which, template, (1,1), (0,1))
                count += 1
    for length in (2, 3):
        for which, template in product(range(5), TEMPLATES):
            assert universal((length,), which, template, (3,), (0,))
            count += 1

    from gluing import certify, wedge
    for length, which in product((2, 3), range(5)):
        def at_endpoint(a):
            (p, q), (s, t) = response((a,), (length,), which, False)
            return wedge(add(p,s), add(q,t))
        assert certify(at_endpoint)
        count += 1
    print(f"{count} transfer inequalities certified for unbounded leaf multiplicities")


def check_trees():
    from random import Random
    from bounded_gaps import coefficients

    rng = Random(39513)
    for _ in range(100):
        gaps = [rng.randrange(2, 8)] if rng.randrange(2) else []
        for _ in range(rng.randrange(1, 5)):
            gaps.extend((rng.choice((1, 3, 6)), rng.randrange(2, 11)))
        leaves = [rng.randrange(1, 9) for _ in range(len(gaps)+1)]
        allowed = good = [1]
        spine = []
        for a, length in zip(leaves, gaps):
            allowed, good, _, _ = side(a, length, allowed, good)
            spine.extend([a]+[0]*length)
        last = leaves[-1]
        spine.append(last)
        count = add(multiply(allowed, [comb(last,k) for k in range(last+1)]), [0]+good)
        reference = coefficients(spine)[::-1]
        assert count+[0]*(len(reference)-len(count)) == reference
        assert all(b*b >= a*c for a,b,c in zip(reference, reference[1:], reference[2:]))
    print("100 paired-gap trees matched the independent tree recurrence")


if __name__ == "__main__":
    check_trees()
    certify_blocks()
