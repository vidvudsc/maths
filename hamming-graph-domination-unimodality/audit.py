"""Build Cartesian products by adjacency and check the curvature bound from subsets."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

from curvature import classes, half_check, shapes


def audit(q):
    vertices=list(product(*(range(x) for x in q)))
    n,b,classes_expected=classes(q)
    e=[sum(1<<j for j,v in enumerate(vertices) if sum(x!=y for x,y in zip(u,v))<=1) for u in vertices]
    assert all(x.bit_count()==b for x in e)
    for x in e:
        actual={}
        # Distinct centers can have equal neighborhoods in a clique.
        for y in e:
            z=(x&y).bit_count()
            actual[z]=actual.get(z,0)+1
        actual[b]-=1
        assert {z:v for z,v in actual.items() if v}=={z:v for z,v in classes_expected.items() if v}
    rows=[0]*(n+1)
    for mask in range(1<<n):
        if all(mask&x!=x for x in e):rows[mask.bit_count()]+=1
    assert all(y*y>=x*z for x,y,z in zip(rows,rows[1:],rows[2:n//2+1]))
    peak=rows.index(max(rows))
    assert all(x<=y for x,y in zip(rows[:peak],rows[1:peak+1]))
    assert all(x>=y for x,y in zip(rows[peak:],rows[peak+1:]))
    f=[Q(c,comb(n,k)) for k,c in enumerate(rows)]
    for t in range(2,n+1):
        bound=Q(0)
        for i,x in enumerate(e):
            for j,y in enumerate(e):
                size=(x|y).bit_count()
                if i!=j and size<=t:
                    bound+=Q((x&~y).bit_count()*(y&~x).bit_count()*comb(t,size),
                             t*(t-1)*comb(n,size))
        assert f[t]-2*f[t-1]+f[t-2]<=bound
    return 1<<n


if __name__=='__main__':
    total=cases=0
    for d in range(1,17):
        for q in shapes(d):
            if prod(q)<=17:
                total+=audit(q)
                cases+=1
    print(cases,'explicit products;',total,'subsets; all curvature bounds passed')
