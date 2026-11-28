"""Finite checks in a separate proof of unimodality for short-legged spiders."""
from math import comb
from verify import counts, modes


def binomial_step(row,first,second):
    return [first*row[0]]+[first*y+second*x for x,y in zip(row,row[1:])]+[second*row[-1]]


def product_step(row,weights):
    result=[0]*(len(row)+len(weights)-1)
    for i,w in enumerate(weights):
        for j,v in enumerate(row):
            result[i+j]+=w*v
    return result


def add_shifted(active,absent):
    n=max(len(active),len(absent)+1)
    return [u+v for u,v in zip(active+[0]*(n-len(active)),[0]+absent+[0]*(n-1-len(absent)))]


def finite(limit=200):
    profiles=corrected=0
    active=absent=[1]
    for c in range(limit):
        base=add_shifted(active,absent)
        work=base
        correction=[comb(c,j) for j in range(c+1)]
        # Check every physical row whose correction can reach beyond the
        # increasing low selected-size tail.
        for b in range(5*c+5):
            f=work.copy()
            for j,v in enumerate(correction):
                f[1+b+c+j]-=v
            assert min(f)>=0
            modes(f)
            if (b==0 or b==5*c+4) and c<=12:
                ref=counts(0,b,c)[::-1]
                assert f==ref[:len(f)] and not any(ref[len(f):])
            corrected+=1
            work=binomial_step(work,1,2)
        stars=active
        for a in range(limit-c):
            f=add_shifted(stars,absent)
            modes(f)
            profiles+=1
            stars=binomial_step(stars,1,1)
        active=product_step(active,(1,3,2))
        absent=product_step(absent,(1,3,1))
    # The central-error bound is maximal at s=200 and decreases thereafter.
    from fractions import Fraction as F
    m=7*limit+4
    assert 3*m*(m+1)*(F(11,12)**limit+F(2,5)**limit)<1
    assert F(11,12)*(1+F(1,limit))**2<1
    print(profiles,'artificial bases and',corrected,'corrected rows passed')


if __name__=='__main__':
    finite()
