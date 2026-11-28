"""Exact Bernstein exclusion of two sector-boundary rays for uniform alternating caterpillars."""
from fractions import Fraction as F
from itertools import product
from math import comb


# A pair (u,v) denotes u + v*sqrt(-3).
def plus(a,b):
    return a[0]+b[0], a[1]+b[1]


def times(a,b):
    return a[0]*b[0]-3*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def scale(a,n):
    return a[0]*n, a[1]*n


def polynomial_product(a,b):
    result = [(0,0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            result[i+j] = plus(result[i+j], times(u,v))
    return result


def ray_polynomial(a,w,B):
    # z=1+x, x=t*(-1+sqrt(-3)). The coefficient index is the power of t.
    units = [(1,0)]
    for _ in range(a+1):
        units.append(times(units[-1],(-1,1)))
    zpower = [scale(units[k],comb(a+1,k)) for k in range(a+2)]
    main = zpower.copy()
    main[a] = plus(main[a],units[a])
    main[a-1] = plus(main[a-1],scale(units[a-1],w))
    out = polynomial_product(main,main)
    for j,value in enumerate(zpower):
        k = j+a-1
        out[k] = plus(out[k],scale(times(units[a-1],value),B))
    return out


def bernstein_box(a):
    n = 2*a+2
    result = {}
    for j in range(2):
        samples = [ray_polynomial(a,w,4*j) for w in (0,F(1,2),1)]
        for k in range(n+1):
            low, mid, high = (p[k] for p in samples)
            middle = plus(scale(mid,2),scale(plus(low,high),F(-1,2)))
            for i,value in enumerate((low,middle,high)):
                result[k,i,j] = scale(value,F(1,comb(n,k)))
    return result, (n,2,1)


def separated(box):
    for u,v in ((1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)):
        projected = [u*x+v*y for x,y in box.values()]
        if min(projected)>0 or max(projected)<0:
            return True
    return False


def halves(box,degrees,axis):
    left, right = {}, {}
    for idx in product(*(range(d+1) if i != axis else (0,) for i,d in enumerate(degrees))):
        def key(k):
            return idx[:axis]+(k,)+idx[axis+1:]
        d = degrees[axis]
        line = [box[key(i)] for i in range(d+1)]
        for k in range(d+1):
            left[key(k)],right[key(d-k)] = line[0],line[-1]
            line = [scale(plus(x,y),F(1,2)) for x,y in zip(line,line[1:])]
    return left,right


def certify(a):
    root,degrees = bernstein_box(a)
    pending = [(root,0)]
    leaves = deepest = 0
    while pending:
        box,depth = pending.pop()
        if separated(box):
            leaves += 1
            deepest = max(deepest,depth)
            continue
        if depth>=45:
            raise ArithmeticError(("unresolved box",a,depth))
        for child in halves(box,degrees,depth%3):
            pending.append((child,depth+1))
    return leaves,deepest


def half_plane_check():
    # Compactified polynomials F and F²-16t²D in ascending powers before compactification.
    first = [1,-6,28,-24,16]
    second = [0]*9
    for i,a in enumerate(first):
        for j,b in enumerate(first):
            second[i+j] += a*b
    for k,val in enumerate((1,-2,4)):
        second[k+2] -= 16*val
    for poly,expected in (
            (first,[F(7,24),F(115,256),F(15,16)]),
            (second,[F(944745,16777216),F(169721,14680064),F(4153,65536),F(177,256)])):
        root = {(k,):(F(v,comb(len(poly)-1,k)),0) for k,v in enumerate(poly)}
        pending = [root]
        minima = []
        while pending:
            current = pending.pop()
            smallest = min(v[0] for v in current.values())
            if smallest>0:
                minima.append(smallest)
            else:
                left,right = halves(current,(len(poly)-1,),0)
                pending.extend((right,left))
        assert minima==expected


def check_prefix_formula():
    from bounded_gaps import coefficients
    checked = 0
    for length in range(1,8):
        for leaves in product((1,2,3),repeat=length):
            spine = [leaves[0]]
            for a in leaves[1:]:
                spine.extend((0,a))
            direct = coefficients(spine)
            for x in (1,2,5):
                z=1+x
                selected=z**leaves[0]
                total=selected+x**(leaves[0]-1)
                for a in leaves[1:]:
                    next_selected=z**(a+1)*total
                    total=next_selected+x**(a-1)*(x*total+selected)
                    selected=next_selected
                assert total*x**length==sum(c*x**k for k,c in enumerate(direct))
            checked += 1
    return checked


if __name__ == "__main__":
    half_plane_check()
    print(f"{check_prefix_formula()} prefix polynomials matched at three integer weights.")
    for a in (1,2,3):
        leaves,depth = certify(a)
        print(f"{a} leaves per support: {leaves} boxes, maximum depth {depth}")
