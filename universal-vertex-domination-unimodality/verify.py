"""Independent integer checks of the universal-vertex proof."""
from itertools import combinations
from math import comb


def numeric_bounds():
    tests = 0
    for n in range(2, 257):
        m = n - 1
        w = 0 if n // 2 <= 8 else 2
        # The central rank is the largest miss probability at each clause size.
        k = (n + 1) // 2
        denom = comb(m, k - 1)
        for a in range(1, m + 1):
            extra = max(0, a * a - w * w) * comb(m - a, k - 1)
            assert 2 * w * w * denom + m * extra <= (n + 1) * denom, (n, a)
            tests += 1
    return tests


def pair_checks():
    # A family of missed clauses after conditioning on any base is itself a
    # collection of nonempty subsets of the still available ordinary sites.
    m = 4
    sites = [1 << i for i in range(m)]
    candidates = range(1, 1 << m)
    tests = 0
    for family_mask in range(1 << len(candidates)):
        family = [a for a in candidates if family_mask & (1 << (a - 1))]
        singles = {v for v in sites if all(v & e for e in family)}
        pairs = 2 * sum(all((i | j) & e for e in family)
                        for i, j in combinations(sites, 2) if i not in singles and j not in singles)
        sizes = [a.bit_count() for a in family]
        if pairs:
            assert len(family) >= 2
            assert pairs <= 2 * min(sizes) * max(sizes)
        for w in range(m + 1):
            assert pairs <= 2 * w * w + sum(max(0, a * a - w * w) for a in sizes)
        tests += 1
    return tests


def all_graphs():
    graphs = 0
    for m in range(7):
        n = m + 1
        edges = list(combinations(range(m), 2))
        for graph_mask in range(1 << len(edges)):
            # Direct subset domination on G, including the designated vertex.
            neighborhoods = [(1 << v) | (1 << m) for v in range(m)] + [(1 << n) - 1]
            for j, (u, v) in enumerate(edges):
                if graph_mask & (1 << j):
                    neighborhoods[u] |= 1 << v
                    neighborhoods[v] |= 1 << u
            counts = [0] * (n + 1)
            for subset in range(1 << n):
                if all(subset & e for e in neighborhoods):
                    counts[subset.bit_count()] += 1
            assert all(counts[k] ** 2 >= counts[k-1] * counts[k+1]
                       for k in range((n + 1) // 2, n))
            peak = counts.index(max(counts))
            assert counts[:peak+1] == sorted(counts[:peak+1])
            assert counts[peak:] == sorted(counts[peak:], reverse=True)
            graphs += 1
    return graphs


if __name__ == '__main__':
    print(numeric_bounds(), 'exact numerical inequalities')
    print(pair_checks(), 'complete four-site clause families')
    print(all_graphs(), 'labelled graphs with a designated universal vertex')
