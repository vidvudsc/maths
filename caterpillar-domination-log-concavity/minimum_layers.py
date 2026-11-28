"""Exact low-rank counts for arbitrarily long runs, truncated in excess above gamma."""
from functools import cache
from itertools import product
from math import comb
from bounded_gaps import coefficients, gap


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@cache
def internal_deficits(slots, deficit):
    return sum(choose(slots, twos) * choose(slots-twos, deficit-2*twos)
               for twos in range(min(slots, deficit//2)+1))


@cache
def run(r, left, right, excess):
    if r < 3:
        direct = gap(r, left, right, False)
        return (direct+[0]*excess)[:excess+1] if r else [1]+[0]*excess
    m, rem = divmod(r, 3)
    result = []
    for u in range(excess+1):
        deficit = 3*u-rem+left+right
        result.append(sum(internal_deficits(m+u-1, deficit-i-j)
                          for i in range(2+left) for j in range(2+right)))
    return result


def low_counts(leaves, gaps, excess):
    def multiply(f, g):
        return [sum(f[i]*g[k-i] for i in range(k+1)) for k in range(excess+1)]
    def active(a):
        return [choose(a, k) for k in range(excess+1)]
    def absent(a):
        return [int(k == a-1) for k in range(excess+1)]
    def combine(f, g):
        return [u+v for u, v in zip(f, g)]
    p, q = active(leaves[0]), absent(leaves[0])
    for a, r in zip(leaves[1:], gaps):
        pp, pm, mm = (run(r, i, j, excess) for i,j in ((1,1),(1,0),(0,0)))
        p, q = (multiply(active(a), combine(multiply(p,pp), multiply(q,pm))),
                multiply(absent(a), combine(multiply(p,pm), multiply(q,mm))))
    return combine(p,q)


if __name__ == "__main__":
    cases = 0
    for a,b,c,r,s in product((1,2,4), (1,2,4), (1,2,4), range(9), range(9)):
        ordinary = coefficients([a]+[0]*r+[b]+[0]*s+[c])
        gamma = 3+r//3+s//3
        expected = (ordinary[gamma:]+[0]*6)[:7]
        assert expected == low_counts((a,b,c),(r,s),6)
        cases += 1
    for size in (30, 300, 3000, 30000):
        for leaves, gaps in [
                ([1]*5, [size+i for i in range(4)]),
                ([size**3,1,2,1], [size,size//3,2]),
                ([1,2]*25, [size]+[2]*48),
                ([1]*21, [0,1,2,11,size]*4)]:
            c = low_counts(leaves,gaps,9)
            assert all(b*b>a*d for a,b,d in zip(c,c[1:],c[2:]))
    print(f"{cases} exact cross-checks and 16 large-parameter low-layer checks passed")
