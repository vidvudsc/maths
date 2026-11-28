"""Certificate for bounded leaf counts and all mixed gap lengths through 26."""
from itertools import product
from random import Random

from bounded_four_gaps import DEN, HIGH, LOW, certify_axis, signed_minors, tables, valid
from latent_gaps import BITS, quick_test


def certify_words(limit=26):
    alphabet=tuple(product(range(1,5),range(limit+1)))
    failed=[{()}]
    length=1
    last_failure=0
    data=[]
    while length<=2*last_failure+1:
        candidates={
            left+(token,)+right
            for j in range(length)
            for left in failed[j] if not left or left[-1][1]!=0
            for right in failed[length-1-j]
            for token in alphabet if token[1]!=0 or not right
        }
        failures=set()
        tested=0
        for w in sorted(candidates):
            if any(w[:i] not in failed[i] and w[i:] not in failed[length-i]
                   for i in range(1,length)):
                continue
            tested+=1
            if not valid(w): failures.add(w)
        failed.append(failures)
        data.append((length,tested,len(failures)))
        if failures: last_failure=length
        length+=1
        tables.cache_clear()
    # Short exceptions can form a whole component only when the final gap is
    # zero. Close the two exterior marks and test the ordinary inequalities.
    closed=0
    for family in failed[1:]:
        for word in family:
            if word[-1][1]!=0: continue
            f,n=tables(word)
            coeff=[sum((DEN-LOW,HIGH-DEN)[p]*f[p,q][k] for p,q in f) for k in range(n+1)]
            assert min(coeff)>0
            assert all(b*b>=a*c for a,b,c in zip(coeff,coeff[1:],coeff[2:]))
            closed+=1
    return data,closed,failed


def close_left(word):
    f,n=tables(word)
    merged={(p,q):[(DEN-LOW)*a+(HIGH-DEN)*b for a,b in zip(f[0,q],f[1,q])]
            for p,q in BITS}
    return all(min(row[:n+1])>0 for row in merged.values()) and quick_test(merged,n)


def certify_large(failed,limit):
    failures=sorted(word for words in failed[1:] for word in words)
    starts=[()]+[word for word in failures if word[-1][1] and not close_left(word)]
    tails=[()]+failures
    total=0
    for r in range(limit+1):
        for left,right in product(starts,tails):
            if not r and right: continue
            for start in (5,8,12,20,35,60):
                if certify_axis(left,r,right,start):
                    assert all(valid(left+((a,r),)+right) for a in range(5,start))
                    break
            else: raise AssertionError((left,r,right))
            total+=1
        tables.cache_clear()
        if r%5==0: print('Certified central gap lengths through',r,flush=True)
    print(len(starts)-1,'possible failing initial runs;',total,'unbounded leaf axes')
    return total


def certify_transitions(failed):
    # Incoming (2,-1), outgoing (36/20,-1/20). Denominator 20 throughout.
    count=0
    for r in range(27):
        for right in sorted(set().union(*failed)):
            if not r and right: continue
            assert certify_axis((),r,right,7,(40,-20)),(r,right)
            count+=1
        tables.cache_clear()
    f,_=tables(((1,29),),left_pair=(40,-20))
    margins=list(signed_minors(f,20))
    assert margins[5][1]==-91878589440000
    print(count,'strong-to-weak boundary axes passed; rank-20 obstruction reproduced',flush=True)


def independent_mixed_gauges():
    from bounded_gaps import coefficients
    from moment_gap_factors import gap_counts
    strong=(4,-2,2)
    weak=(36,-1,20)
    rng=Random(80253)
    for _ in range(70):
        h=rng.randint(2,8)
        leaves=[rng.randint(1,16) for _ in range(h)]
        gaps=[rng.choice((1,2,4,5,12,26,27,31,42)) for _ in range(h-1)]+[0]
        spine=[]
        for a,r in zip(leaves,gaps): spine.extend([a]+[0]*r)
        ref=coefficients(spine)[::-1]
        radix=1<<len(ref)
        def ev(poly):
            n=0
            for c in reversed(poly): n=n*radix+c
            return n
        left=weak
        vec=[left[2]-left[1],left[0]-left[2]]
        scale=sum(vec)
        for a,r in zip(leaves,gaps):
            right=weak if r<=26 else strong
            active=left[2]*sum(vec)*(1+radix)**a
            absent=radix*(left[0]*vec[0]+left[1]*vec[1])
            A,B,C=(ev(gap_counts(r,i,j)) for i,j in ((1,1),(1,0),(0,0)))
            u,v=active*A+absent*B,active*B+absent*C
            vec=[-right[1]*u+right[2]*v,right[0]*u-right[2]*v]
            scale*=left[2]*(right[0]-right[1])
            left=right
        assert sum(vec)==scale*ev(ref)
    print('70 mixed-basis products matched every independent tree coefficient',flush=True)


if __name__=='__main__':
    data,closed,failed=certify_words()
    assert [row[2] for row in data]==[13,10,1,0,0,0,0]
    print(data,flush=True)
    print(closed,'exceptional terminal words passed after physical closure',flush=True)
    independent_mixed_gauges()
    certify_large(failed,26)
    certify_transitions(failed)
