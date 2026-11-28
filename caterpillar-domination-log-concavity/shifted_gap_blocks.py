"""Local, all-length certificates for a support together with its following gap."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
from random import Random

from arbitrary_gap_factors import (JUMP, certify_transport, convolution, dominates_product, endpoints,
                                   hessian_minors, multiply_monomials)
from latent_gaps import BITS, minors, quick_test, singleton
from moment_gap_factors import gap_counts

PAIR=(4,-2)  # doubled values, high then low
UNIT=[1,1,1,1]


@cache
def boundary_polys(a,pair):
    base=[1]
    for _ in range(a):
        base=convolution(base,UNIT)
    result=[]
    for weight in pair:
        row=[2*v for v in base]
        row[1]+=weight
        row[2]+=weight
        result.append(row)
    return result


def combine(left,alpha,right,beta):
    result=Counter({i:alpha*v for i,v in left.items()})
    for i,v in right.items(): result[i]+=beta*v
    return result


def sparse_rows(a,terminal,extra=0):
    left=boundary_polys(a,PAIR)
    right=([1],[1]) if terminal else endpoints(PAIR)
    @cache
    def row(t,p,q):
        s=convolution(left[p],right[q])
        for _ in range(2+extra-t): s=convolution(s,JUMP)
        return {(i,):v for i,v in enumerate(s) if v}
    return row


def short_transport(poly):
    # For d=2 or 3 and a fixed index sum, comparing first and last positions
    # tests all proper prefix inequalities on sorted tuples.
    bysum=defaultdict(list)
    for i,v in poly.items():
        if v:
            assert 2<=len(i)<=3
            bysum[sum(i)].append((i,v))
    for group in bysum.values():
        sources=sorted(((i,v) for i,v in group if v>0),reverse=True)
        demands=sorted(((i,-v) for i,v in group if v<0),reverse=True)
        bins=defaultdict(list)
        j=0
        for n,need in demands:
            while j<len(sources) and sources[j][0][0]>=n[0]:
                p,supply=sources[j]
                bins[p[-1]].append([p,supply])
                j+=1
            for k in range(n[-1],-1,-1):
                stack=bins[k]
                while stack and need:
                    p,supply=stack[-1]
                    assert dominates_product(p,n)
                    take=min(need,supply)
                    need-=take
                    if take==supply: stack.pop()
                    else: stack[-1][1]-=take
                if not need: break
            assert need==0,n


def compare_correlations(a,terminal=False,extra=0,row=None,direction_limits=(3,3)):
    if row is None: row=sparse_rows(a,terminal,extra)
    tests=0
    for p,q in (BITS if not terminal else ((0,0),(1,0))):
        w,x,xx=(row(t,p,q) for t in (0,1,2))
        A=combine(multiply_monomials(x,x),1,multiply_monomials(w,xx),-1)
        short_transport(A)
        tests+=1
        directions=((1,0),) if terminal else ((1,0),(0,1))
        for dp,dq in directions:
            i,j=p+dp,q+dq
            if max(i,j)>1: continue
            b,e=row(0,i,j),row(1,i,j)
            xb=multiply_monomials(x,b)
            E=combine(xb,1,multiply_monomials(w,e),-1)
            xE=multiply_monomials(x,E)
            bA=multiply_monomials(b,A)
            for sign in (-1,1):
                short_transport(combine(xb,direction_limits[dq],E,sign*8))
                short_transport(combine(bA,1,xE,sign))
                tests+=2
        if not terminal and p==q==0:
            bc=multiply_monomials(row(0,1,0),row(0,0,1))
            cross=combine(bc,1,multiply_monomials(w,row(0,1,1)),-1)
            for sign in (-1,1):
                short_transport(combine(bc,1,cross,sign*4))
                tests+=1
    return tests


def direct(a,r,terminal=None,selected_only=False,limit=None):
    # Four tables in omissions. The optional final star has neutral weight.
    n=a+r-r//3+(terminal or 0)
    degree=n+2 if limit is None else limit
    f={bits:[0]*(degree+1) for bits in BITS}
    h,l=PAIR
    for p,q in BITS:
        for i,j in BITS:  # 1 means omitted
            if selected_only and i: continue
            if terminal is None:
                right=((h,-2),(-l,2))[q][j]
                tail=0
                shift=i
            else:
                right=1
                tail=terminal if not j else 0
                shift=i+j
            scale=(PAIR[p] if i else 2)*right
            free=(a if not i else 0)+tail
            g=gap_counts(r,1-i,1-j)
            for s,count in enumerate(g):
                if not count or shift+s>degree: continue
                for t in range(min(free,degree-shift-s)+1):
                    f[p,q][shift+s+t]+=scale*count*comb(free,t)
    return f,n


def box_test(f,n):
    assert all(min(row[:n+1])>0 and not any(row[n+1:]) for row in f.values())
    assert quick_test(f,n)


def forward_nonnegative(rows):
    for values in zip(*rows):
        diff=list(values)
        while diff:
            assert diff[0]>=0
            diff=[b-a for a,b in zip(diff,diff[1:])]


def short_gaps_and_singletons():
    for r,start in ((0,7),(1,6),(2,6)):
        # Certify the selected baseline at a=6. All larger baselines multiply
        # by (1+x)^b. An omitted support adds at ranks at most r+1.
        box_test(*direct(6,r,selected_only=True))
        length=r+1
        degree=6*(length+2)
        rows=[]
        for a in range(start,start+degree+1):
            f,_=direct(a,r,limit=length+2)
            rows.append([v for u,w in BITS for k in range(length+1)
                         for v in (f[u,w][k],*minors(f,k,u,w))])
        assert min(rows[0])>=0
        forward_nonnegative(rows)
        box_test(*direct(start,r))
    rows=[]
    for a in range(25,44):
        f=singleton(a,(PAIR,PAIR))
        rows.append([z for p,q in BITS for k in (0,1)
                     for z in minors(f,k,p,q)])
    forward_nonnegative(rows)


BAD={1:{1,2,4,5,7,8,10,11,13,14,16,17,20,23,26},
     2:{1,2,3,4,5},3:{1,2},4:{1},5:{1}}


def check_finite(a,terminal=None,extra=0):
    b=terminal or 0
    failures=set()
    for r in range(1,3*(a+b+3+extra)+1):
        f,n=direct(a,r,terminal)
        assert all(not any(row[n+1:]) for row in f.values())
        if any(min(row[:n+1])<=0 for row in f.values()) or not quick_test(f,n):
            failures.add(r)
    if terminal is None:
        assert failures==BAD.get(a,set()),(a,failures)
    else:
        assert max(failures,default=0)<=26 and (a<6 or not failures)
    return failures


def small_certificate(a,terminal):
    extra=8 if a==1 else (0 if terminal else {2:4,3:2,4:0,5:0}[a])
    if (a==1) or terminal:
        right=([1],[1]) if terminal else endpoints(PAIR)
        for _,poly in hessian_minors(boundary_polys(a,PAIR),right,extra,terminal):
            if terminal:
                short_transport(poly)
            else:
                groups=defaultdict(dict)
                for t,v in poly.items(): groups[sum(t)][t]=v
                for group in groups.values(): certify_transport(group)
    else:
        compare_correlations(a,extra=extra)
    return extra


def cross_gap():
    # Strong on the left, weak on the right, both with denominator 20.
    ends=(((0,20,20,40),(0,40,40,20)),((0,16,16,36),(0,21,21,1)))
    @cache
    def row(t,p,q):
        v=convolution(ends[0][p],ends[1][q])
        for _ in range(38-t): v=convolution(v,JUMP)
        return {(i,):c for i,c in enumerate(v) if c}
    compare_correlations(0,row=row,direction_limits=(1,5))
    inv=(((40,-20),(20,20)),((36,-20),(1,20)))
    for r in range(27,118):
        f={(p,q):[sum(inv[0][p][i]*inv[1][q][j]*gap_counts(r,1-i,1-j)[k]
                      for i,j in BITS) for k in range(r+1)]+[0,0] for p,q in BITS}
        box_test(f,r-r//3)
    print('Strong/weak standalone gap certified for every length from 27',flush=True)


def compare_distance_coefficients():
    rng=Random(289160)
    cases=0
    for _ in range(100):
        a=rng.randint(1,24)
        b=rng.choice((None,1,2,3,4,5,6))
        r=rng.randint(9,98)
        f,_=direct(a,r,b)
        total=a+r+1+(b+1 if b else 0)
        k=rng.randint(a+(b or 0)+3,total)
        exponent=k-a-(b or 0)-1
        power=[1]
        for _ in range(exponent): power=convolution(power,JUMP)[:r+2]
        right=boundary_polys(b,(2,2)) if b else endpoints(PAIR)
        for p,q in BITS:
            local=convolution(boundary_polys(a,PAIR)[p],right[q])
            value=sum(v*power[r+1-i] for i,v in enumerate(local) if 0<=r+1-i<len(power))
            physical=f[p,q][total-k] if total-k<len(f[p,q]) else 0
            assert value==(2 if b else 1)*physical
            cases+=1
    print(cases,'distance-formula comparisons passed',flush=True)


def independent_trees():
    from bounded_gaps import coefficients
    rng=Random(394621)
    for i in range(60):
        h=rng.randint(2,7)
        leaves=[rng.choice((6,7,9,16,24,25,30)) for _ in range(h)]
        if i%2: leaves[-1]=6
        gaps=[rng.choice((1,2,3,4,9,14,34)) for _ in range(h-1)]
        spine=[leaves[0]]
        for r,a in zip(gaps,leaves[1:]): spine.extend([0]*r+[a])
        ref=coefficients(spine)
        radix=1<<len(ref)
        def evaluate(row):
            value=0
            for c in reversed(row): value=radix*value+c
            return value
        # Begin with the mean-one exterior weights for (2,-1).
        vec=[2,1]
        scale=3
        for j,r in enumerate(gaps):
            last=(j==len(gaps)-1)
            f,_=direct(leaves[j],r,leaves[-1] if last else None)
            if last:
                actual=sum(v*evaluate(f[p,0]) for p,v in enumerate(vec))
                scale*=2
            else:
                vec=[sum(v*evaluate(f[p,1-q]) for p,v in enumerate(vec)) for q in (0,1)]
                scale*=2*(PAIR[0]-PAIR[1])
        assert actual==scale*evaluate(ref[::-1])
    print('60 independent coefficient comparisons passed',flush=True)


if __name__=='__main__':
    short_gaps_and_singletons()
    independent_trees()
    cross_gap()
    compare_distance_coefficients()
    for b in range(1,7):
        terminal=boundary_polys(b,(2,2))[0]
        assert min(terminal)>0 and all(y*y>=x*z for x,y,z in zip(terminal,terminal[1:],terminal[2:]))
    for a in range(1,6):
        for last in (False,True):
            extra=small_certificate(a,last)
            for b in (range(1,7) if last else (None,)):
                check_finite(a,b,extra)
    print('Small supports certified with the stated finite exceptions',flush=True)
    count=0
    for a in range(6,25):
        for b in (None,6):
            for terminal in (range(1,7) if b else (None,)):
                check_finite(a,terminal)
            count+=compare_correlations(a,b is not None)
    print(count,'transport inequalities and all short-gap checks passed')
