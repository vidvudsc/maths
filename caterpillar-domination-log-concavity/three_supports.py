"""Exact certificates for three supports with one short intervening bare run."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb

from double_broom import operators


@cache
def spine_assignments(r, s):
    """Group permitted spine selections by selected supports and number omitted."""
    sites = r + s + 3
    supports = (0, r + 1, sites - 1)
    bare = [i for i in range(sites) if i not in supports]
    counts = Counter()
    for chosen in range(1 << sites):
        if all(chosen & (7 << (i - 1)) for i in bare):
            present = tuple(i for i, site in enumerate(supports) if chosen & (1 << site))
            counts[present, sites - chosen.bit_count()] += 1
    return counts


@cache
def omission_counts(leaves, r, s):
    result = [0] * (sum(leaves) + r + s + 4)
    for (present, omitted), count in spine_assignments(r, s).items():
        free = sum(leaves[i] for i in present)
        for k in range(free + 1):
            result[omitted + k] += count * comb(free, k)
    return result


def ordered(poly):
    return all(v >= 0 for (i, j), v in poly.items() if i < j)


def add_shift(out, source, y, z, multiplier=1):
    for (i, j), value in source.items():
        if value:
            out[i+y, j+z] += multiplier * value


def check_case(r, s, compare_lengths):
    @cache
    def transformed(indices, leaves):
        if not indices:
            p = omission_counts(leaves, r + int(compare_lengths), s)
            q = [0] + omission_counts(leaves, r, s)
            out = Counter()
            for i, a in enumerate(p):
                for j, b in enumerate(q):
                    out[i, j] += a*b
                    out[j, i] -= a*b
            return out
        axis = len(indices) - 1
        out = Counter()
        for (advance, y, z), c in operators[indices[-1]].items():
            args = list(leaves)
            args[axis] += advance
            add_shift(out, transformed(indices[:-1], tuple(args)), y, z, c)
        return out

    refined = 0
    for left, right in product(range(4), repeat=2):
        mats = [transformed((left, middle, right), (1, 1, 1)) for middle in range(4)]
        if not ordered(mats[0]) or not ordered(mats[3]):
            raise ArithmeticError((r, s, compare_lengths, left, right))
        if ordered(mats[1]) and ordered(mats[2]):
            continue
        refined += 1
        degree = max((max(i, j) for a in mats[1:3] for (i, j), v in a.items() if v),
                     default=0)
        for m in range(degree + 3):
            combined = Counter()
            for source, length in ((mats[1], m), (mats[2], m - 1)):
                for i in range(length + 1):
                    add_shift(combined, source, i, length - i)
            if not ordered(combined):
                raise ArithmeticError((r, s, compare_lengths, left, right, m))
    transformed.cache_clear()
    return refined


if __name__ == "__main__":
    cases = refined = 0
    for s in (1, 2, 3):
        for compare_lengths, lengths in ((False, (1, 2, 3)), (True, (2, 3, 4))):
            for r in lengths:
                refined += check_case(r, s, compare_lengths)
                cases += 1
    print(f"{cases} length assertions passed; {refined} endpoint operator pairs needed the refined certificate")
