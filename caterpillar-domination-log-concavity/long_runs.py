"""Exact identities used for long bare runs, including the effect of a fixed 00 cut."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

from minimum_layers import run


@cache
def words(r, p, q):
    result = Counter()
    for mask in range(1 << r):
        bits = (q << (r+1)) | (mask << 1) | p
        if all(bits & (7 << i) for i in range(r)):
            result[mask.bit_count()] += 1
    return result


def rational_series(r, p, q, weight):
    # Multiply x*b_p*b_q by the series for 1/(1-x*(z+z²+z³)).
    series = [1]
    for k in range(1, r):
        series.append(weight*sum(series[max(0,k-3):k]))
    return weight*sum(series[r-1-i-j] for i in range(2+p) for j in range(2+q)
                      if i+j <= r-1)


def split_counts(left, right, p, q, first, second):
    if first or second:
        parts = (words(left,p,first), words(right,second,q))
        forced = first+second
    else:
        parts = (words(left-1,p,1), words(right-1,1,q))
        forced = 2
    result = Counter()
    for i,u in parts[0].items():
        for j,v in parts[1].items():
            result[i+j+forced] += u*v
    return result


def check_kernel(r):
    # With both off-diagonal entries positive, translation puts all four rank indices in [0,r].
    distrib = {(p,q): [0]*(r//3)+run(r,p,q,r-r//3) for p,q in product((0,1),repeat=2)}
    def entry(row, col):
        k = col//2-row//2
        return distrib[1-row%2,col%2][k] if 0 <= k <= r else 0
    count = 0
    for row in (0,1):
        for later in range(row+1,2*r+2):
            for col in range(2*(later//2),2*r+2):
                for right in range(col+1,2*r+2):
                    if entry(row,col)*entry(later,right) < entry(row,right)*entry(later,col):
                        raise ArithmeticError((r,row,later,col,right))
                    count += 1
    return count


if __name__ == "__main__":
    algebra = partitions = 0
    for r in range(3,16):
        for p,q in product((0,1),repeat=2):
            counts = words(r,p,q)
            m = r//3
            assert run(r,p,q,r-m) == [counts[i] for i in range(m,r+1)]
            for x in (Fraction(1,13), Fraction(1,3), Fraction(1), Fraction(9,2)):
                assert rational_series(r,p,q,x) == sum(v*x**k for k,v in counts.items())
                algebra += 1
    for left,right in product(range(2,6),repeat=2):
        r = left+right+2
        for p,q in product((0,1),repeat=2):
            observed = {s:Counter() for s in product((0,1),repeat=2)}
            for mask in range(1 << r):
                bits = (q << (r+1)) | (mask << 1) | p
                if all(bits & (7 << i) for i in range(r)):
                    s = (mask >> left & 1, mask >> (left+1) & 1)
                    observed[s][mask.bit_count()] += 1
            for (f,s),poly in observed.items():
                assert split_counts(left,right,p,q,f,s) == poly
                partitions += 1
    print(f"{algebra} rational evaluations and {partitions} conditional cut polynomials passed.")
    print(f"{sum(check_kernel(r) for r in range(23))} ordered rank-kernel minors passed.")
