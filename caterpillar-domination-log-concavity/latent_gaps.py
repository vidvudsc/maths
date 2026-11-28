"""Exact local certificates for the one-bare-vertex caterpillar theorem."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
from subprocess import run
import argparse

BITS = tuple(product(range(2), repeat=2))
# All support weights are represented by their doubled values, high then low.
NORMAL = (7, 0)
WEAK = (3, 1)
STRONG = (18, -14)
BAD = tuple((a,b) for a,b in product(range(1,5),repeat=2)
            if min(a,b)==1 and max(a,b)>1)
SHORT = ((),) + tuple((a,) for a in range(1,48)) + BAD


@cache
def binomials(n):
    return tuple(comb(n,k) for k in range(n+1))


@cache
def interior(free, quadratics):
    if not quadratics:
        return binomials(free)
    row=interior(free,quadratics[:-1])
    result=[0]*(len(row)+2)
    for k,v in enumerate(row):
        result[k]+=v
        result[k+1]+=3*v
        result[k+2]+=quadratics[-1]*v
    return tuple(result)


def tables(leaves, weights=(NORMAL,NORMAL), fixed=None, gaps=None):
    """Four times physical counts, with optional fixed middle support status."""
    if gaps is None: gaps=(1,)*(len(leaves)-1)
    if len(gaps)!=len(leaves)-1 or any(r not in (1,3) for r in gaps):
        raise ValueError("each internal gap must have length one or three")
    n = sum(leaves)+sum((r+1)//2 for r in gaps)
    f = {p:[0]*(n+4) for p in BITS}
    for s in product(range(2),repeat=len(leaves)):
        if fixed is not None and s[fixed[0]]!=fixed[1]:
            continue
        free = sum(a*b for a,b in zip(leaves,s))
        free += sum(bool(a or b) for a,b,r in zip(s,s[1:],gaps) if r==1)
        quadratics=tuple(sorted(1+a+b for a,b,r in zip(s,s[1:],gaps) if r==3))

        shift = len(leaves)-sum(s)
        for p,q in BITS:
            weight = (2 if s[0] else weights[0][p])*(2 if s[-1] else weights[1][q])
            if weight:
                for j,c in enumerate(interior(free,quadratics),shift):
                    f[p,q][j] += weight*c
    return f,n


def minors(f,k,u,v):
    """Principal minors of minus the Schur complement times the yy pivot."""
    ck, cx, cxx = f[u,v][k:k+3]
    a = cx*cx - ck*cxx
    yield a
    if u==0:
        cu,cxu = f[1,v][k:k+2]
        b = cu*cu
        e = cx*cu - ck*cxu
        yield a*b-e*e
    if v==0:
        cv,cxv = f[u,1][k:k+2]
        c = cv*cv
        g = cx*cv - ck*cxv
        yield a*c-g*g
    if u==v==0:
        h = cu*cv - ck*f[1,1][k]
        yield b*c-h*h
        yield a*b*c + 2*e*g*h - a*h*h-b*g*g-c*e*e


def test_tables(f,n):
    return all(value>=0 for u,v in BITS for k in range(n+1)
               for value in minors(f,k,u,v))


def singleton(a,weights):
    return {(p,q):[4*comb(a,k)+(weights[0][p]*weights[1][q] if k==1 else 0)
                   for k in range(4)] for p,q in BITS}


def check_singletons():
    for left,right,start in ((NORMAL,NORMAL,48),(NORMAL,STRONG,637),
                             (STRONG,STRONG,637),((7,-2),(7,-2),64),(WEAK,WEAK,48)):
        rows=[]
        for a in range(start,start+19):
            f=singleton(a,(left,right))
            assert min(row[1] for row in f.values())>0
            rows.append([z for u,v in BITS for k in (0,1) for z in minors(f,k,u,v)])
        for values in zip(*rows):
            sequence=list(values)
            while sequence:
                assert sequence[0]>=0, (left,right,start,values)
                sequence=[b-a for a,b in zip(sequence,sequence[1:])]
    for side in SHORT[1:]:
        assert test_tables(*tables(side,(WEAK,WEAK))),side


def quick_test(f,n):
    # Same tests as minors(), fused for the small-block enumeration.
    for u,v in BITS:
        for k in range(n+1):
            ck,cx,cxx=f[u,v][k:k+3]
            a=cx*cx-ck*cxx
            if a<0: return False
            if u==0:
                cu,cxu=f[1,v][k:k+2]
                b=cu*cu
                e=cx*cu-ck*cxu
                if a*b<e*e: return False
            if v==0:
                cv,cxv=f[u,1][k:k+2]
                c=cv*cv
                g=cx*cv-ck*cxv
                if a*c<g*g: return False
            if u==v==0:
                h=cu*cv-ck*f[1,1][k]
                if b*c<h*h or a*b*c+2*e*g*h<a*h*h+b*g*g+c*e*e: return False
    return True


def check_small():
    leaf=range(1,48)
    gaps=(1,3)
    for r in gaps:
        bad={(a,b) for a in leaf for b in leaf
             if not quick_test(*tables((a,b),gaps=(r,)))}
        assert bad==(set(BAD) if r==1 else set())
    counts=[]
    families=((((a,b,c),g) for a in leaf for b in leaf for c in range(1,a+1)
               for g in product(gaps,repeat=2)),
              (((a,b,c,d),(1,mid,last)) for a,b in BAD for c in leaf for d in leaf
               for mid,last in product(gaps,repeat=2)),
              (((a,b,c,d,e),(1,i,j,1)) for a,b in BAD for c in leaf for d,e in BAD
               for i,j in product(gaps,repeat=2)))
    for family in families:
        count=0
        for block,g in family:
            assert quick_test(*tables(block,gaps=g)),(block,g)
            count+=1
        counts.append(count)
        print('Completed family of',count,'small blocks',flush=True)
    return counts


def medium_blocks(executable):
    sides=[((),())]
    for side in SHORT[1:]:
        for r in (1,3):
            sides.append((side,(r,)+(1,)*(len(side)-1)))
    cases=list(combinations_with_replacement(sides,2))
    checks=undecided=0
    for start in range(0,len(cases),128):
        payload=[]
        expected=0
        for idx in range(start,min(start+128,len(cases))):
            (left,lg),(right,rg)=cases[idx]
            leaves=left[::-1]+(48,)+right
            gaps=lg[::-1]+rg
            active,n=tables(leaves,fixed=(len(left),1),gaps=gaps)
            absent,_=tables(leaves,fixed=(len(left),0),gaps=gaps)
            assert quick_test(active,n),(left,right,gaps,'selected baseline')
            last=max(k for row in absent.values() for k,v in enumerate(row) if v)
            expected+=(637-48)*(last+1)
            payload.append(f'{idx} {last}')
            for table in (active,absent):
                payload.extend(' '.join(format(table[p][k],'x') for p in BITS)
                               for k in range(last+3))
        proc=run([executable],input='\n'.join(payload)+'\n',capture_output=True,
                 text=True,check=True)
        stats=proc.stderr.split()
        assert int(stats[0])==expected
        assert int(stats[3])==len(proc.stdout.splitlines())
        checks+=int(stats[0])
        undecided+=int(stats[3])
        for line in proc.stdout.splitlines():
            idx,a,k=map(int,line.split())
            (left,lg),(right,rg)=cases[idx]
            f,_=tables(left[::-1]+(a,)+right,gaps=lg[::-1]+rg)
            assert all(z>=0 for u,v in BITS for z in minors(f,k,u,v)),(left,a,right,k)
    print(len(cases),'medium shapes,',checks,'rank checks,',undecided,'fallbacks',flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('part',choices=['small','medium','local'])
    parser.add_argument('--checker',type=Path)
    args=parser.parse_args()
    if args.part=='medium':
        if args.checker is None: parser.error('supply the compiled moment_medium.cpp with --checker')
        medium_blocks(args.checker.resolve())
    elif args.part=='small':
        check_small()
    else:
        check_singletons()
        print('Singleton Newton certificates and short weak blocks passed')
