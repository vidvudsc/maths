"""Finite Newton expansions of the doubled rank matrices of a bare gap."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, gcd

from binary_layers import VECTORS, times
from minimum_layers import run


def flatten_normalize(layers):
    values = tuple(i for layer in layers for i in layer)
    divisor = gcd(*values)
    if not divisor:
        return ()
    return tuple(tuple(i//divisor for i in layer) for layer in layers)


def kron(a, b):
    return tuple(x*y for x in a for y in b)


def plus(a, b):
    return tuple(x+y for x,y in zip(a,b))


@cache
def gap(r, k):
    return tuple(run(r, p, q, k)[k] for p,q in ((1,1),(1,0),(0,1),(0,0)))


def boundary_gap(r, total, u, v):
    rows = []
    for k in range(total+1):
        first, second = gap(r,k), gap(r,total-k)
        rows.append(plus(kron(times(u,first),times(v,second)),
                         kron(times(v,first),times(u,second))))
    return rows


def difference_atoms(evaluate, degree):
    yield from (evaluate(r) for r in range(3))
    for rem in range(3):
        rows = [evaluate(3*m+rem) for m in range(1, degree+2)]
        while rows:
            yield rows[0]
            rows = [[tuple(y-x for x,y in zip(prev,next_))
                     for prev,next_ in zip(a,b)] for a,b in zip(rows,rows[1:])]


def end_gaps(total):
    atoms = set()
    for u,v in combinations_with_replacement(VECTORS,2):
        for item in difference_atoms(lambda r: boundary_gap(r,total,u,v), 3*total+4):
            arr = flatten_normalize(item)
            if arr:
                atoms.add(arr)
    return atoms


def binary_end():
    return {(kron(u,v),kron(v,u)) for u,v in product(VECTORS, repeat=2)}


def gap_tensor(r, total):
    mats = []
    for i in range(total+1):
        f, g = gap(r,i), gap(r,total-i)
        mats.append(tuple(f[2*(p//2)+q//2]*g[2*(p%2)+q%2]
                          for p,q in product(range(4),repeat=2)))
    return mats


def middle_gaps(total):
    atoms = set()
    for values in difference_atoms(lambda r: gap_tensor(r,total), 3*total+4):
        arr = flatten_normalize(values)
        if arr:
            atoms.add(arr)
    return atoms


def bridge_pair(m, n):
    return tuple(m[2*(i//2)+j//2]*n[2*(i%2)+j%2] + n[2*(i//2)+j//2]*m[2*(i%2)+j%2]
                 for i,j in product(range(4), repeat=2))

def check_newton(max_total):
    # Beyond the interpolation grid, reconstruct the whole tensor and compare
    # both with the exact single-gap formula and with direct short-word counts.
    from bounded_gaps import gap as enumerate_gap
    for r in range(12):
        for p,q in product((0,1), repeat=2):
            direct = enumerate_gap(r,p,q,False)
            for k in range(max_total+1):
                assert run(r,p,q,k)[k] == (direct[k] if k < len(direct) else 0)
    for total in range(1,max_total+1):
        degree = 3*total+4
        samples = list(difference_atoms(lambda r: gap_tensor(r,total), degree))[3:]
        for rem in range(3):
            coeffs = samples[rem*(degree+1):(rem+1)*(degree+1)]
            for m in (degree+7,1003):
                actual = gap_tensor(3*m+rem,total)
                for k,row in enumerate(actual):
                    for j,value in enumerate(row):
                        assert value == sum(comb(m-1,d)*term[k][j]
                                            for d,term in enumerate(coeffs))


def check_tree_patterns(leaves, gaps):
    # Construct the actual graph with labeled leaf vertices and enumerate subsets.
    n = 0
    edges, features, matrices = [], [], []
    for i,a in enumerate(leaves):
        center = n
        n += 1+a
        for j in range(a):
            leaf = center+j+1
            edges.append((center,leaf))
            features.append((center,leaf,j))
            zero = (1,0,0,int(j==0))
            one = (1,0,0,int(j!=0))
            matrices.append((zero,one))
        if i < len(gaps):
            r = gaps[i]
            bare = tuple(range(n,n+r))
            edges.extend(zip((center,)+bare, bare+(n+r,)))
            features.append((None,bare,r//3))
            matrices.append([gap(r,k) for k in range(r-r//3+1)])
            n += r

    balls = [1 << i for i in range(n)]
    for u,v in edges:
        balls[u] |= 1 << v
        balls[v] |= 1 << u
    found = Counter()
    for subset in range(1 << n):
        if not all(subset & b for b in balls):
            continue
        degree = []
        for center, leaf_or_bare, offset in features:
            if center is None:
                degree.append(sum((subset >> i)&1 for i in leaf_or_bare)-offset)
            elif subset & (1 << center):
                degree.append((subset >> leaf_or_bare)&1)
            else:
                degree.append(int(offset!=0))
        found[tuple(degree)] += 1
    # All-selected supports make the entire product of local rank intervals feasible.
    for w in product(*(range(len(m)) for m in matrices)):
        row = (1,1)
        for m,k in zip(matrices,w):
            row = times(row,m[k])
        assert found[w] == sum(row)
    by_rank = {}
    for degree, count in found.items():
        by_rank.setdefault(sum(degree), []).append((degree,count))
    checked = 0
    for s in range(1,5):
        margins = Counter()
        for k,sign in ((s,1),(s-1,-1)):
            for (u,x),(v,y) in product(by_rank.get(k,()),by_rank.get(2*s-k,())):
                total = tuple(i+j for i,j in zip(u,v))
                margins[total] += sign*x*y
        assert all(value >= 0 for value in margins.values())
        checked += len(margins)
    return checked
