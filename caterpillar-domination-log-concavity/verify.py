"""Check the interval criterion and its caterpillar application with integer counts."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tree-domination-unimodality"))
from caterpillars import coefficients


def antichains(n):
    # Minimal intervals have strictly increasing left and right endpoints.
    for size in range(n + 1):
        for left in combinations(range(1, n + 1), size):
            for right in combinations(range(1, n + 1), size):
                if all(a <= b for a, b in zip(left, right)):
                    yield list(zip(left, right))


def rank_counts(n, intervals):
    terminal = n + 1
    h = [min((b for a, b in intervals if a > i), default=terminal)
         for i in range(terminal)]
    row = [1] + [0] * terminal
    counts = []
    for _ in range(n + 1):
        nxt = [0] * (terminal + 1)
        for i, cap in enumerate(h):
            for j in range(i + 1, cap + 1):
                nxt[j] += row[i]
        counts.append(nxt[terminal])
        row = nxt
    assert all(b*b >= a*c for a, b, c in zip(counts, counts[1:], counts[2:]))
    return counts


def subset_counts(n, intervals):
    masks = [((1 << (b-a+1)) - 1) << (a-1) for a, b in intervals]
    counts = [0] * (n + 1)
    for s in range(1 << n):
        if all(s & mask for mask in masks):
            counts[s.bit_count()] += 1
    return counts


def caterpillar_intervals(bits):
    order = []
    for i, supported in enumerate(bits):
        # Spine and leaf labels are 2i and 2i+1.
        leaf_first = i + 1 < len(bits) and not bits[i+1]
        block = [2*i, 2*i+1] if supported else [2*i]
        order.extend(reversed(block) if leaf_first else block)
    positions = {label: i for i, label in enumerate(order, 1)}
    intervals = []
    for i, supported in enumerate(bits):
        hood = [2*i, 2*i+1] if supported else [2*i-2, 2*i, 2*i+2]
        sites = [positions[v] for v in hood]
        assert max(sites) - min(sites) + 1 == len(sites)
        intervals.append((min(sites), max(sites)))
    return rank_counts(len(order), intervals)


if __name__ == "__main__":
    families = trees = 0
    for n in range(8):
        for intervals in antichains(n):
            assert rank_counts(n, intervals) == subset_counts(n, intervals)
            families += 1
    for n in range(2, 14):
        for middle in product((0, 1), repeat=n-2):
            bits = (1,) + middle + (1,)
            if any(triple == (0, 1, 0) for triple in zip(bits, bits[1:], bits[2:])):
                continue
            assert caterpillar_intervals(bits) == coefficients(bits)
            trees += 1
    print(f"{families} interval antichains matched subset counts; {trees} caterpillar encodings matched the tree recurrence")
