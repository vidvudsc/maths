"""Exact exchange, Hessian and physical-contraction checks for marked gaps."""
from functools import cache
from itertools import combinations, product
from random import Random

from latent_gaps import BITS, NORMAL, WEAK, STRONG, tables
from two_site_gaps import determinant


@cache
def gap_counts(length,left,right):
    # A bare vertex is dominated precisely when its length-three window
    # contains a selected vertex. The first two bits require no test yet.
    dp={(left,):[1]}
    for i in range(length+1):
        nxt={}
        for word,counts in dp.items():
            for b in ((right,) if i==length else (0,1)):
                if len(word)==2 and not any((*word,b)):
                    continue
                state=(*word,b)[-2:]
                target=nxt.setdefault(state,[0]*(min(i+1,length)+1))
                for k,v in enumerate(counts):
                    target[k+int(i<length and not b)]+=v
        dp=nxt
    return [sum(row[k] for row in dp.values()) for k in range(length+1)]


def gap_table(length,left,right):
    inverses=[((hi,-2),(-lo,2)) for hi,lo in (left,right)]
    f={}
    for p,q in BITS:
        rows=[(inverses[0][p][i]*inverses[1][q][j],gap_counts(length,1-i,1-j))
              for i,j in BITS]
        f[p,q]=[sum(mult*row[k] for mult,row in rows) for k in range(length+1)]
    return f


def exchange(points):
    moves={}
    for p in points:
        for i in range(4):
            for j in range(4):
                v=list(p)
                v[i]-=1
                v[j]+=1
                moves[p,i,j]=tuple(v) in points
    return all(any(a[j]<b[j] and moves[a,i,j] and moves[b,j,i] for j in range(4))
               for a in points for b in points for i in range(4) if a[i]>b[i])


def check_factor(f):
    if min(min(row) for row in f.values())<0: return False
    degree=max(k+p+q for (p,q),row in f.items() for k,v in enumerate(row) if v)
    points={(degree-k-p-q,k,p,q) for (p,q),row in f.items() for k,v in enumerate(row) if v}
    if not exchange(points): return False
    def coeff(k,p,q):
        return f[p,q][k] if (p,q) in f and k<len(f[p,q]) else 0
    for p,q in BITS:
        for k in range(degree-1-p-q):
            h=[[coeff(k+(i==1)+(j==1),p+(i==2)+(j==2),q+(i==3)+(j==3))
                for j in range(4)] for i in range(4)]
            sums=[sum(row) for row in h]
            mass=sum(sums)
            for size in (1,2,3):
                for ids in combinations(range(1,4),size):
                    mat=[[mass]+[sums[j] for j in ids]]
                    mat.extend([[sums[i]]+[h[i][j] for j in ids] for i in ids])
                    if (-1)**size*determinant(mat)<0: return False
    return True


def compare_trees():
    from bounded_gaps import coefficients
    rng=Random(11671)
    for example in range(100):
        pieces=[tuple(rng.randint(1,5) for _ in range(rng.randint(1,3)))
                for _ in range(rng.randint(1,5))]
        internals=[tuple(rng.choice((1,3)) for _ in sites[1:]) for sites in pieces]
        joins=[rng.choice(((NORMAL,NORMAL),(WEAK,STRONG),(STRONG,WEAK)))
               for _ in range(len(pieces)-1)]
        lengths=[rng.randint(1,9) for _ in joins]
        ends=[rng.choice((NORMAL,WEAK,STRONG)) for _ in range(2)]
        spine=[]
        for i,sites in enumerate(pieces):
            if i: spine.extend([0]*lengths[i-1])
            for j,a in enumerate(sites):
                if j: spine.extend([0]*internals[i][j-1])
                spine.append(a)
        reference=coefficients(spine)
        radix=1 << len(reference)
        def evaluate(row):
            value=0
            for c in reversed(row): value=value*radix+c
            return value
        # Support encoding is [high,low]. End probabilities give E(weight)=1.
        def end_weights(pair): return (2-pair[1],pair[0]-2)
        state=end_weights(ends[0])
        scale=sum(state)
        for i,sites in enumerate(pieces):
            pair=(joins[i-1][1] if i else ends[0],joins[i][0] if i<len(joins) else ends[1])
            f,_=tables(sites,pair,gaps=internals[i])
            state=[sum(state[p]*evaluate(f[p,q]) for p in (0,1)) for q in (0,1)]
            scale*=4
            if i<len(joins):
                l,r=joins[i]
                g=gap_table(lengths[i],l,r)
                state=[sum(state[p]*evaluate(g[1-p,1-q]) for p in (0,1)) for q in (0,1)]
                scale*=(l[0]-l[1])*(r[0]-r[1])
        weights=end_weights(ends[1])
        assert sum(a*b for a,b in zip(state,weights))==scale*sum(weights)*evaluate(reference[::-1]),example
    print('100 marked products matched all independent tree coefficients')


def obstruction():
    # Three one-leaf supports with internal gaps 1 and 2. Column order y,x,v.
    def entry(k,q):
        total=0
        for s in product((0,1),repeat=3):
            degree=sum(s)
            poly=[1]
            for _ in range(degree):
                poly=[a+b for a,b in zip([0]+poly,poly+[0])]
            for i,r in enumerate((1,2)):
                other=gap_counts(r,s[i],s[i+1])
                row=[0]*(len(poly)+len(other)-1)
                for j,a in enumerate(poly):
                    for t,b in enumerate(other): row[j+t]+=a*b
                poly=row
            index=k-(3-degree)
            if 0<=index<len(poly):
                total+=(2 if s[0] else NORMAL[0])*(2 if s[-1] else NORMAL[q])*poly[index]
        return total
    h=[[entry(5,0),entry(6,0),entry(5,1)],
       [entry(6,0),entry(7,0),entry(6,1)],
       [entry(5,1),entry(6,1),0]]
    assert determinant(h)==-16848
    print('Mixed 1,2 block obstruction reproduced:',h)


if __name__=='__main__':
    for pair in ((NORMAL,NORMAL),(WEAK,STRONG),(STRONG,STRONG),((7,-2),(7,-2))):
        lengths=[r for r in range(1,31) if check_factor(gap_table(r,*pair))]
        expected = ([r for r in range(1,31) if r%3!=2] if pair==(NORMAL,NORMAL)
                    else [1,3] if pair==(WEAK,STRONG) else list(range(1,31)))
        assert lengths==expected
        print(pair,lengths,flush=True)
    compare_trees()
    obstruction()
