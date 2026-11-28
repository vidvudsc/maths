"""Denormalized Lorentzian certificates for the two-site gap factorization."""
from functools import cache
from itertools import combinations, product
from math import comb

BITS = tuple(product((0,1),repeat=4))
CHARGES = tuple(product((0,1),repeat=2))
INDICES = tuple(ids for n in range(1,6) for ids in combinations(range(1,6),n))


def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0


@cache
def block(leaves, force_left, force_right):
    # Condition on the supports. A gap permits 1+2x+x^2 if both supports
    # are selected, and 1+2x otherwise; leaves of selected supports are free.
    h = len(leaves)
    result = [0]*(sum(leaves)+2*(h-1)+1)
    for status in product((0,1),repeat=h):
        if (force_left and not status[0]) or (force_right and not status[-1]):
            continue
        both = sum(p*q for p,q in zip(status,status[1:]))
        free = sum(a*p for a,p in zip(leaves,status)) + 2*both
        others = h-1-both
        shift = h-sum(status)
        for j in range(others+1):
            for k in range(free+1):
                result[shift+j+k] += (2**j)*comb(others,j)*comb(free,k)
    return result


@cache
def term(leaves, charge, k, bits):
    if max(bits)>1:
        return 0
    mask = (charge[0],charge[0],charge[1],charge[1])
    omissions = [1-b if paid else b for b,paid in zip(bits,mask)]
    degree = k-sum(paid*b for b,paid in zip(omissions,mask))
    poly = block(leaves, min(omissions[:2]), min(omissions[2:]))
    return poly[degree] if 0<=degree<len(poly) else 0


def make_hessian(leaves, charge, k, bits):
    # Coordinate order y, x, then the four binary marks. Factorials cancel.
    base = (k,)+bits
    h = []
    for i in range(6):
        row = []
        for j in range(6):
            idx = list(base)
            if i: idx[i-1] += 1
            if j: idx[j-1] += 1
            row.append(term(leaves,charge,idx[0],tuple(idx[1:])))
        h.append(row)
    return h


def determinant(matrix):
    # Fraction-free Gaussian elimination with row pivoting.
    mat = [row.copy() for row in matrix]
    sign, prev = 1, 1
    for k in range(len(mat)-1):
        pivot = next((i for i in range(k,len(mat)) if mat[i][k]), None)
        if pivot is None:
            return 0
        if pivot!=k:
            mat[k],mat[pivot] = mat[pivot],mat[k]
            sign = -sign
        value = mat[k][k]
        for i in range(k+1,len(mat)):
            for j in range(k+1,len(mat)):
                mat[i][j] = (value*mat[i][j]-mat[i][k]*mat[k][j])//prev
        prev = value
    return sign*mat[-1][-1]


def minors(h):
    sums = [sum(row) for row in h]
    mass = sum(sums)
    for ids in INDICES:
        mat = [[mass]+[sums[j] for j in ids]]+[[sums[i]]+[h[i][j] for j in ids] for i in ids]
        yield (-1)**len(ids)*determinant(mat)


def test_finite(leaves, charge):
    degree = sum(leaves)+2*(len(leaves)-1)+4
    checked = 0
    for bits in BITS:
        for k in range(degree-1-sum(bits)):
            h = make_hessian(leaves,charge,k,bits)
            assert min(minors(h))>=0, (leaves,charge,k,bits)
            checked += 1
    return checked


def check_unbounded(base=8):
    count = 0
    for charge,bits,j in product(CHARGES,BITS,(-1,0,1)):
        mask = (charge[0],charge[0],charge[1],charge[1])
        k = j+sum(c*(1-b) for b,c in zip(bits,mask))
        if k<0:
            continue
        values = [tuple(minors(make_hessian((a,),charge,k,bits))) for a in range(base,base+19)]
        for ids,margin in zip(INDICES,zip(*values)):
            sequence = list(margin[:3*(len(ids)+1)+1])
            while sequence:
                assert sequence[0]>=0, (charge,bits,j,ids,sequence[0])
                sequence = [b-a for a,b in zip(sequence,sequence[1:])]
            count += 1
    return count


def partition(leaves):
    pieces = []
    i = 0
    while i < len(leaves):
        if leaves[i] >= 3:
            pieces.append((leaves[i:i+1],True))
            i += 1
        else:
            j = i+1
            while j < len(leaves) and leaves[j] <= 2:
                j += 1
            while i+3 <= j:
                pieces.append((leaves[i:i+3],True))
                i += 3
            if i < j:
                pieces.append((leaves[i:j],False))
                i = j
    return pieces


def compare_trees():
    from random import Random
    from bounded_gaps import coefficients
    rng = Random(271828)
    for _ in range(60):
        leaves = tuple(rng.choice((1,1,2,3,7)) for _ in range(rng.randrange(2,12)))
        pieces = partition(leaves)
        states = tuple(product((0,1),repeat=2))
        spine = [leaves[0]]
        for a in leaves[1:]:
            spine.extend((0,0,a))
        ref = coefficients(spine)
        radix = 1 << len(ref)
        expected = 0
        for c in ref:
            expected = expected*radix+c
        prev = {(0,0):1}
        for i,(aa,flexible) in enumerate(pieces):
            # On each internal boundary choose the left block if flexible.
            pay_left = int(i>0 and not pieces[i-1][1])
            pay_right = int(i<len(pieces)-1 and flexible)
            assert flexible or not (pay_left or pay_right)
            charge = (pay_left,pay_right)
            degree = sum(aa)+2*(len(aa)-1)+4
            nxt = {s:0 for s in states}
            for left,number in prev.items():
                for right in states:
                    bits = tuple((1-b if paid else b)
                                 for b,paid in zip(left+right,(pay_left,)*2+(pay_right,)*2))
                    value = 0
                    for k in range(degree,-1,-1):
                        value = value*radix + term(aa,charge,k,bits)
                    nxt[right] += number*value
            prev = nxt
        assert prev[(0,0)] == expected
    print("60 complete block products matched the independent tree recurrence")


if __name__ == "__main__":
    compare_trees()
    checked = sum(test_finite((a,),charge) for a,charge in product(range(3,8),CHARGES))
    for length in (1,2,3):
        charges = CHARGES if length==3 else ((0,0),)
        for leaves,charge in product(product((1,2),repeat=length),charges):
            checked += test_finite(leaves,charge)
    print(f"{checked} finite Hessians passed",flush=True)
    print(f"{check_unbounded()} polynomial minor inequalities passed")
