"""Certificates for arbitrary numbers of two-edge legs with few other legs."""
from math import comb
from verify import counts, modes
from unimodality import binomial_step


def artificial(a,b,c):
    row = counts(a,b,c)[::-1]
    if a == 0:
        for j in range(c+1):
            row[1+b+c+j] += comb(c,j)
    while row and not row[-1]:
        row.pop()
    return row


def interleaves(f,g):
    if not len(g)<=len(f)<=len(g)+1:
        return False
    length=max(len(f),len(g))+3
    f=[0]+f+[0]*(length-len(f))
    g=[0]+g+[0]*(length-len(g))
    return all(f[k+1]*g[k]>=f[k]*g[k+1] and f[k]*g[k]>=f[k+1]*g[k-1]
               for k in range(1,length))


def lc(row):
    return min(row)>0 and all(y*y>=x*z for x,y,z in zip(row,row[1:],row[2:]))


def moved(a,b,c,kind):
    if kind==1: return a-1,b,c
    if kind==2: return a+1,b-1,c
    return a,b+1,c-1


def mode_check(a,b,c,other):
    lo,hi=modes(counts(a,b,c))
    ml,mh=modes(counts(*other))
    assert max(lo-mh,ml-hi)<=1


def exceptional_pair():
    # For b=3t+r the two polynomials share (1+2x)^(3t+r-1).
    # Clear the common binomial mass at index 2t of this factor.
    # The fixed exterior degrees are at most four.
    from fractions import Fraction
    from math import prod
    def delta(poly,r,t,h):
        n=3*t+r-1
        k=2*t
        def mass(j):
            s=h-j
            assert abs(s)<=10
            if s>=0:
                return Fraction(2**s*prod(n-k-i for i in range(s)),
                                prod(k+i+1 for i in range(s)))
            d=-s
            return Fraction(prod(k-i for i in range(d)),
                            2**d*prod(n-k+i+1 for i in range(d)))
        ans=sum(v*mass(j) for j,v in enumerate(poly))
        # Ratio mass(k+h-j)/mass(k); denominator divides this fixed product,
        # up to powers of 2. Terms with 3t offsets cancel in normalization.
        clear=2**10*prod(2*t+i for i in range(1,11))*prod(t+r-1+i for i in range(1,11))
        return ans*clear
    def nonnegative(poly,r,h,sign,base=10):
        diffs=[sign*(delta(poly,r,t,h+1)-delta(poly,r,t,h)) for t in range(base,base+21)]
        assert all(v.denominator==1 for v in diffs)
        while diffs:
            assert diffs[0]>=0,(r,h,sign)
            diffs=[y-x for x,y in zip(diffs,diffs[1:])]
    f=[1,5,7,2]  # (1+2x)((1+x)^2+x)
    g=[1,4,3,1]  # (1+x)^3+x
    assert f==artificial(2,1,0) and g==artificial(3,0,0)
    for r in range(3):
        b=30+r
        intervals=[]
        for poly,other in ((f,(2,b,0)),(g,(3,b-1,0))):
            row=artificial(*other)
            m=row.index(max(row))-20
            nonnegative(poly,r,m-1,1)
            nonnegative(poly,r,m,-1)
            intervals.append(m)
        assert intervals[0]-intervals[1] in (0,1,2)
    for b in range(1,30): mode_check(2,b,0,(3,b-1,0))


def certify(limit=80):
    comparisons=direct=0
    prefix={}
    def initial_modes(a,b,c):
        key=(a,c)
        if key not in prefix:
            work=artificial(a,0,c)
            values=[]
            for t in range(5*limit+12):
                physical=work.copy()
                if not a:
                    for j in range(c+1):
                        physical[1+t+c+j]-=comb(c,j)
                values.append(modes(physical))
                work=binomial_step(work,1,2)
            prefix[key]=values
        return prefix[key][b]
    for a in range(limit+1):
        for c in range(limit+1-a):
            for kind in (1,2,3):
                if (kind==1 and a==0) or (kind==3 and c==0):continue
                if (a,c,kind)==(2,0,2):continue
                start=int(kind==2)
                for b in range(start,start+9):
                    other=moved(a,b,c,kind)
                    f,g=artificial(a,b,c),artificial(*other)
                    if lc(f) and lc(g) and interleaves(f,g): break
                else: raise AssertionError((a,c,kind))
                first=b
                # Correcting the artificial row can only affect the low
                # selected-size tail. At b>=5c+4 that tail is increasing.
                if not a:first=max(first,5*c+4)
                if other[0]==0:first=max(first,5*other[2]+4+b-other[1])
                for j in range(start,first):
                    small=moved(a,j,c,kind)
                    if a<=1 and small[0]<=1:
                        lo,hi=initial_modes(a,j,c)
                        ml,mh=initial_modes(*small)
                        assert max(lo-mh-2,ml-hi)<=0,(a,j,c,kind)
                    else:
                        mode_check(a,j,c,small)
                    direct+=1
                comparisons+=1
    exceptional_pair()
    print(comparisons,'unbounded length-two-leg families plus one exceptional family;',direct,
          'finite boundary comparisons')


if __name__=='__main__':
    certify()
