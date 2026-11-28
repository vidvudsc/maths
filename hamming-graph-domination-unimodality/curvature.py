"""Sufficient count of positive second differences for regular Hamming graphs."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def shapes(total,least=1):
    if total==0:
        yield ()
    for d in range(least,total+1):
        for tail in shapes(total-d,d):yield (d+1,)+tail


def classes(q):
    n=prod(q)
    b=1+sum(v-1 for v in q)
    counts={}
    for v in q:counts[v]=counts.get(v,0)+v-1
    two=sum((v-1)*(w-1) for v,w in combinations(q,2))
    counts[2]=counts.get(2,0)+two
    counts[0]=n-1-sum(counts.values())
    return n,b,counts


def half_check(q):
    n,b,overlaps=classes(q)
    t=n//2
    if t<2:return True
    def contained(u,t):
        return Q(comb(t,u),comb(n,u)) if u<=t else Q(0)
    upper=sum(n*count*(b-z)**2*contained(2*b-z,t) for z,count in overlaps.items() if count)
    upper/=t*(t-1)
    k=t-1
    lower=1-n*contained(b,k)
    return upper<=Q(n+1,k*(n-k))*lower**2


if __name__=='__main__':
    failed=[];count=0
    for d in range(1,14):
        for q in shapes(d):
            count+=1
            if not half_check(q):failed.append(q)
    assert count==372 and not failed
    assert 12*15**2+6*15**3<2**15 and 16**3<2*15**3
    print(count,'finite shapes;',len(failed),'remaining:',failed)
