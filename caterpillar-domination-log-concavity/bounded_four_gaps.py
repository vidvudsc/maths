"""Exact finite-block proof for arbitrary leaf counts and gaps of at most four."""
from functools import cache
from itertools import product
from random import Random

from latent_gaps import BITS, quick_test
from moment_gap_factors import gap_counts

HIGH, LOW, DEN = 36, -1, 20
SMALL=tuple(product(range(1,5),range(1,5)))
END=tuple((a,0) for a in range(1,5))


@cache
def tables(word,forced=None,left_pair=(HIGH,LOW)):
    # A token is a support and its outgoing gap. Only the final token may have
    # gap zero, which closes the block independently of the dummy right status.
    n=sum(a+r-r//3 for a,r in word)
    width=sum(a+r+1 for a,r in word)+16
    radix=1<<width
    def packed(row):
        value=0
        for c in reversed(row): value=value*radix+c
        return value
    gaps={r:[packed(gap_counts(r,s,t)) for s,t in ((1,1),(1,0),(0,0))]
          for _,r in word}
    f={}
    for p in (0,1):
        u,v=DEN,left_pair[p]
        for i,(a,r) in enumerate(word):
            u*=(1+radix)**a
            v*=radix
            if forced==(i,0): u=0
            if forced==(i,1): v=0
            A,B,C=gaps[r]
            u,v=u*A+v*B,u*B+v*C
        for q,value in enumerate((HIGH*u-DEN*v,-LOW*u+DEN*v)):
            coeffs=[]
            for _ in range(n+3):
                c=(value+radix//2)%radix-radix//2
                coeffs.append(c)
                value=(value-c)//radix
            assert value==0
            f[p,q]=coeffs
    return f,n


def valid(word,left_pair=(HIGH,LOW)):
    f,n=tables(word,left_pair=left_pair)
    return all(min(row[:n+1])>0 and not any(row[n+1:]) for row in f.values()) and quick_test(f,n)


def small_cases():
    bad1=[(x,) for x in SMALL+END if not valid((x,))]
    bad2=[(x,y) for x in SMALL for y in SMALL+END if not valid((x,y))]
    for a,b,c in product(SMALL,SMALL,SMALL+END):
        assert valid((a,b,c))
    for u,v in bad2:
        for a,b in product(SMALL,SMALL+END):
            if v[1]: assert valid((u,v,a,b))
            if b[1]: assert valid((a,b,u,v))
        for a in SMALL:
            for w,z in bad2:
                if v[1]: assert valid((u,v,a,w,z))
    tables.cache_clear()
    return [()]+bad1+bad2


def signed_minors(f,k):
    # Return (degree bound, value). At fixed k an entry has degree at most
    # k plus the number of x coordinates incremented.
    for u,v in BITS:
        w,x,d=f[u,v][k:k+3]
        yield k,w
        yield 2*k+2,x*x-w*d
        if not u:
            b,e=f[1,v][k:k+2]
            yield 3*k+2,2*x*b*e-w*e*e-d*b*b
        if not v:
            c,j=f[u,1][k:k+2]
            yield 3*k+2,2*x*c*j-w*j*j-d*c*c
        if not u and not v:
            g=f[1,1][k]
            yield 2*k,2*b*c-w*g
            yield 4*k+2,(w*d*g*g+2*x*c*e*g+2*x*b*j*g+2*b*c*e*j
                        -2*w*e*j*g-x*x*g*g-2*b*c*d*g-b*b*j*j-c*c*e*e)


def certify_axis(left,r,right,start=5,left_pair=(HIGH,LOW)):
    word=left+((start,r),)+right
    U,n=tables(word,(len(left),1),left_pair)
    V,_=tables(word,(len(left),0),left_pair)
    return certify_tables_axis(U,V,n)


def certify_tables_axis(U,V,n):
    assert all(min(row[:n+1])>0 and not any(row[n+1:]) for row in U.values())
    assert quick_test(U,n), 'selected baseline'
    last=max(k for row in V.values() for k,v in enumerate(row) if v)
    selected={p:row[:last+3] for p,row in U.items()}
    rows=[]
    for i in range(4*last+3):
        f={p:[x+y for x,y in zip(selected[p],V[p])] for p in BITS}
        if i==0:
            assert all(min(row[:last+1])>0 for row in f.values())
        data=[item for k in range(last+1) for item in signed_minors(f,k)]
        if i==0:
            bounds=[d for d,v in data]
        rows.append([v for d,v in data])
        for row in selected.values():
            for k in range(len(row)-1,0,-1):row[k]+=row[k-1]
    for j,(values,d) in enumerate(zip(zip(*rows),bounds)):
        seq=list(values[:d+1])
        while seq:
            if seq[0]<0: return False
            seq=[b-a for a,b in zip(seq,seq[1:])]
    return True


def large_cases(sides):
    total=0
    for r in range(5):
        for left,right in product(sides,repeat=2):
            word=left+((5,r),)+right
            if any(not gap for _,gap in word[:-1]): continue
            # A later Newton base can sharpen a sufficient positivity test.
            for start in (5,8,12,20,35,60):
                if certify_axis(left,r,right,start):
                    assert all(valid(left+((a,r),)+right) for a in range(5,start))
                    break
            else: raise AssertionError(('uncertified',word))
            total+=1
        tables.cache_clear()
        print('Finished outgoing gap',r,flush=True)
    return total


def check_trees():
    from bounded_gaps import coefficients
    rng=Random(410021)
    for _ in range(80):
        h=rng.randint(1,11)
        leaves=[rng.choice((1,2,3,4,5,7,12)) for _ in range(h)]
        gaps=[rng.randint(1,4) for _ in range(h-1)]+[0]
        word=tuple(zip(leaves,gaps))
        spine=[]
        for a,r in word: spine.extend([a]+[0]*r)
        ref=coefficients(spine)[::-1]
        f,n=tables(word)
        left=(DEN-LOW,HIGH-DEN)
        scale=DEN*(HIGH-LOW)**2
        for k,value in enumerate(ref):
            marked=sum(left[p]*f[p,q][k] for p,q in BITS) if k<=n else 0
            assert marked==scale*value
    tables.cache_clear()
    print('80 full tree polynomials matched the independent recurrence',flush=True)


if __name__=='__main__':
    check_trees()
    sides=small_cases()
    print('Short attachments:',len(sides),flush=True)
    print(large_cases(sides),'unbounded leaf-count axes passed')
