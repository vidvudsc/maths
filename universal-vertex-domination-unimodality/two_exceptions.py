"""Check the two exceptional neighborhoods at the first possible valley pivot."""
from math import comb


def audit(n):
    m = n-1
    k = (n+1)//2+1
    if k >= n or k-1 <= 2:
        return []
    denominator = comb(m,k-1)
    miss = [comb(m-r,k-1) for r in range(m+1)]
    coefficients = []
    for w in range(9):
        penalties = [max(0,r*r-w*w)*miss[r] for r in range(m+1)]
        base = 2*w*w*denominator+(m-2)*max(penalties)
        coefficients.append((base,penalties))
    failed = []
    for a in range(2,m+1):
        for b in range(a,m+1):
            ordinary = min(base+q[a]+q[b] for base,q in coefficients)
            base = ordinary+2*(a*miss[a]+b*miss[b])
            for c in range(max(0,a+b-m), a+1):
                union = a+b-c
                inside = 2*(a-c)*(b-c)*comb(m-union,k-2)
                target = (n+1)*(denominator-miss[a]-miss[b]+miss[union])
                if base+inside > target:
                    failed.append((a,b,c))
    return failed


if __name__ == '__main__':
    failures = [(n,t) for n in range(18,193) for t in audit(n)]
    assert all(a == 2 and b <= 6 and n <= 102 for n,(a,b,c) in failures)
    print(len(failures), 'unexcluded order/degree/intersection triples; all have a pendant vertex,')
    print('other closed neighborhood at most six, and order at most 102')
