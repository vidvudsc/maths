"""Finite binomial certificate and direct small-graph audit for one missing neighbor."""
from itertools import combinations
from math import comb


def finite_bounds():
    cases = 0
    for n in range(2,73):
        k = (n+1)//2+1
        if k >= n:
            continue
        m = n-1
        miss = [comb(m-r,k-1) for r in range(m+1)]
        denominator = miss[0]
        for a in range(2,m+1):
            for w in range(7):
                penalty = [max(0,r*r-w*w)*miss[r] for r in range(1,m+1)]
                cost = (2*w*w*denominator+(m-1)*max(penalty)
                        +(max(0,a*a-w*w)+2*a+n+1)*miss[a])
                if cost <= (n+1)*denominator:
                    break
            else:
                raise AssertionError((n,a))
            cases += 1
    return cases


def small_graphs():
    checks = 0
    for m in range(1,7):
        n = m+1
        edges = list(combinations(range(m),2))
        for code in range(1 << len(edges)):
            # Designated site m misses exactly site zero.
            nh = [(1 << i) | ((1 << m) if i else 0) for i in range(m)] + [(1<<n)-2]
            for j,(u,v) in enumerate(edges):
                if code >> j & 1:
                    nh[u] |= 1 << v
                    nh[v] |= 1 << u
            row = [0]*(n+1)
            for s in range(1 << n):
                if all(s&e for e in nh):
                    row[s.bit_count()] += 1
            peak = row.index(max(row))
            assert row[:peak+1] == sorted(row[:peak+1]) and row[peak:] == sorted(row[peak:], reverse=True)
            checks += 1
    return checks


if __name__ == '__main__':
    print(finite_bounds(), 'finite size/degree bounds and', small_graphs(), 'labelled graphs checked')
