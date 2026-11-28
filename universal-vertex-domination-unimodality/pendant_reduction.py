"""Exact second-stage certificate at the remaining two-exception pivots."""
from fractions import Fraction as Q
from functools import cache
from math import comb

from two_exceptions import audit


@cache
def component_bound(order, k, exceptional_size, clauses):
    """The numerator B of the discrete-curvature bound and the pivot success factor."""
    m = order-1
    denominator = comb(m,k-1)
    miss = [comb(m-r,k-1) for r in range(m+1)]
    caps = []
    for w in range(10):
        penalties = [max(0,r*r-w*w)*miss[r] for r in range(m+1)]
        cap = 2*w*w*denominator + (clauses-bool(exceptional_size))*max(penalties)
        if exceptional_size:
            cap += penalties[exceptional_size]+2*exceptional_size*miss[exceptional_size]
        caps.append(cap)
    hit = denominator-miss[exceptional_size] if exceptional_size else denominator
    return Q(min(caps),denominator), Q(hit,denominator)


if __name__ == '__main__':
    ranks = special = redundant = 0
    for n in range(18,103):
        for a,b,c in audit(n):
            assert a == 2
            if c == 2:
                redundant += 1
                continue
            order = n-1
            m = order-1
            for k in range((n+1)//2,3*n//4):
                if n%2 == 0 and b == 2 and c == 0 and k == n//2:
                    special += 1
                    continue
                weight = Q(order-k,m)
                fixed_support, hit_fixed = component_bound(order,k,0 if c else b,m-1)
                fixed_leaf, hit_leaf = component_bound(m,k,b-c,m-1)
                correction = 1 + Q(1,2*(order-k))
                assert correction*(fixed_support+weight*fixed_leaf) <= (order+1)*(hit_fixed+weight*hit_leaf), (n,b,c,k)
                ranks += 1
    print(ranks,'rational pivot inequalities;',special,'initial pivots covered by two leaves;',redundant,'nested-clause tuples')
