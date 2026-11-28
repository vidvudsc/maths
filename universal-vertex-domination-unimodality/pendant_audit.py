"""Independently verify the support split against direct subset enumeration."""
from math import comb
from random import Random


def counts(clauses, n):
    result = [0]*(n+1)
    for s in range(1<<n):
        if all(s&c for c in clauses):
            result[s.bit_count()] += 1
    return result


def check(n, common, rng):
    # Sites n-1, n-2, n-3, and 0 represent e, z, y, and w respectively.
    e, z, y, w = n-1, n-2, n-3, 0
    nh = [1<<i for i in range(n)]
    def join(i,j):
        nh[i] |= 1<<j
        nh[j] |= 1<<i
    join(y,z)
    if common:
        join(y,w)
    for i in range(1,n-2):
        join(i,e)
    for i in range(n-2):
        for j in range(i):
            if (j,i) != (w,y) and rng.randrange(4)==0:
                join(i,j)
    # Ensure w has a neighbor when it does not share the leaf's support.
    if nh[w] == 1<<w:
        join(w,1)
    ordinary = [i for i in range(n) if i not in (z,y)]
    def project(mask):
        return sum(1<<j for j,i in enumerate(ordinary) if mask>>i&1)
    absent = counts([project(nh[i]) for i in ordinary],n-2)
    present = counts([project(nh[i]) for i in ordinary if not (nh[i]>>y&1)],n-2)
    whole = counts(nh,n)
    from_split = [0]*(n+1)
    for k,(a,b) in enumerate(zip(absent,present)):
        from_split[k+1] += a+b
        from_split[k+2] += b
    assert from_split == whole
    peak = whole.index(max(whole))
    assert whole[:peak+1] == sorted(whole[:peak+1]) and whole[peak:] == sorted(whole[peak:],reverse=True)
    # Independently check the comparison F_(k-1) / F_k used for the mixture.
    N = n-1
    for k in range(1,N):
        assert (2*(N-k)*from_split[k]*comb(N,k)
                <= (2*(N-k)+1)*from_split[k+1]*comb(N,k-1))


if __name__ == '__main__':
    rng = Random(61043)
    total = 0
    for n in range(6,15):
        for common in (False,True):
            for _ in range(12):
                check(n,common,rng)
                total += 1
    print(total,'direct graph/polynomial splits and neighboring-rank comparisons checked')
