"""Alternative checks of the split, the transport checker and long actual gaps."""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

from arbitrary_gap_factors import certify_transport, multiply_monomials
from mixed_mark_certificate import (BITS, checked_box, coefficient_pair, coefficient_triple,
                                    direct_table, size, tables, triple_transport)
from mixed_reduction import right_gap_table


def audit_transport():
    rng = Random(108349)
    comparisons = 0
    for n in range(2,8):
        triples = list(combinations_with_replacement(range(n),3))
        for _ in range(24):
            a,b,c = [[rng.randint(-3,5) for _ in range(n)] for _ in range(3)]
            f,g,h = ({(i,):x for i,x in enumerate(row)} for row in (a,b,c))
            reference = multiply_monomials(f,multiply_monomials(g,h))
            matrix = [[coefficient_pair(b,c,i,j) for j in range(n)] for i in range(n)]
            assert all(reference[t]==coefficient_triple(a,matrix,*t) for t in triples)
            weights = Counter({t:rng.randint(-2,3) for t in triples})
            # Agreement against an independent bipartite max-flow test.
            try:
                for total in range(3*n-2):
                    certify_transport({t:v for t,v in weights.items() if sum(t)==total})
                reference_ok = True
            except AssertionError:
                reference_ok = False
            assert triple_transport(n,lambda i,j,k: weights[i,j,k])==reference_ok
            comparisons += 1
    return comparisons


def evaluate(row,radix):
    total = 0
    for value in reversed(row):
        total = total*radix+value
    return total


def audit_splits():
    rng = Random(408116)
    for case in range(30):
        left = rng.choice(((),((1,8),(1,1)),((1,1),(1,5),(1,1))))
        right = rng.choice(((),((1,26),),((1,2),(1,1)),((1,1),(1,0))))
        a = rng.choice((2,6,18,33))
        r = (600+case%3) if case<9 else rng.randint(3,70)
        reference,n = tables(left+((a,r),)+right)
        if case<9:
            # These direct full Hessian tests lie beyond the finite strips.
            assert checked_box(reference,n)
        # Evaluate integer omission counts in a radix large enough to distinguish
        # every coefficient of both the glued and the unsplit marked polynomials.
        radix = 1 << (size(left)+size(right)+a+r+32)
        selected,_ = tables(left+((a,0),),(len(left),1))
        omitted,_ = tables(left+((a,0),),(len(left),0))
        partial,_ = right_gap_table(r,right)
        for p,q in BITS:
            active = evaluate(selected[p,0],radix)
            absent = evaluate(omitted[p,0],radix)
            first = (20*active+40*absent,20*active-20*absent)
            actual = sum(first[i]*evaluate(partial[1-i,q],radix) for i in (0,1))
            assert actual==19200*evaluate(reference[p,q],radix)
        tables.cache_clear()
    return 30


if __name__=='__main__':
    print(audit_transport(),'independent transport and monomial comparisons',flush=True)
    print(audit_splits(),'split identities at every coefficient, including nine long-gap Hessian checks')
