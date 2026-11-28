"""All-length marked-block certificates for the 549 families in mixed_reduction."""
from functools import cache, reduce
from math import gcd

from arbitrary_gap_factors import JUMP, convolution
from mixed_reduction import (BITS, checked_box, check_local_rows, close_left, compare_formula,
                             certify_words, left_distance, remaining_families, right_distance,
                             right_gap_table, size, tables)


def pad(row, count):
    result = list(row)
    for _ in range(count):
        result = convolution(result, [1, 1, 1])
    return result


def coefficient_pair(left, right, i, j):
    value = left[i] * right[j]
    if i != j:
        value += left[j] * right[i]
    return value


def coefficient_triple(linear, quadratic, i, j, k):
    value = linear[i] * quadratic[j][k]
    if j != i:
        value += linear[j] * quadratic[i][k]
    if k != j:
        value += linear[k] * quadratic[i][j]
    return value


def pair_transport(n, term):
    for total in range(2*n-1):
        surplus = 0
        for i in range(total//2, max(-1,total-n), -1):
            surplus += term(i,total-i)
            if surplus < 0:
                return False
    return True


def triple_transport(n, term):
    for total in range(3*n-2):
        available = [0]*n
        occupied = 0
        # Process in decreasing smallest index, then increasing largest index.
        for i in range(total//3, max(-1,total-2*n+1), -1):
            for j in range((total-i)//2, max(i-1,total-i-n), -1):
                k = total-i-j
                value = term(i,j,k)
                if value > 0:
                    available[k] += value
                    occupied |= 1 << k
                elif value < 0:
                    need = -value
                    while need:
                        eligible = occupied & ((2 << k)-1)
                        if not eligible:
                            return False
                        pos = eligible.bit_length()-1
                        take = min(need,available[pos])
                        available[pos] -= take
                        need -= take
                        if not available[pos]:
                            occupied ^= 1 << pos
    return True


def check_direction(pair, extra):
    # Strip a COMMON scalar and monomial, including the z^extra from U^extra.
    start = min(i for row in pair for i,v in enumerate(row) if v)
    scalar = reduce(gcd,(v for row in pair for v in row))
    f,g = (pad([v//scalar for v in row[start:]],extra) for row in pair)
    x,e = convolution(f,JUMP),convolution(g,JUMP)
    w,b = convolution(x,JUMP),convolution(e,JUMP)
    n = max(map(len,(f,x,e,w,b)))
    w,x,d,b,e = (row+[0]*(n-len(row)) for row in (w,x,f,b,e))
    def matrix(term):
        return [[term(i,j) for j in range(n)] for i in range(n)]
    xb = matrix(lambda i,j: coefficient_pair(x,b,i,j))
    coupling = matrix(lambda i,j: xb[i][j]-coefficient_pair(w,e,i,j))
    for sign in (-1,1):
        if not pair_transport(n,lambda i,j: 3*xb[i][j]+sign*8*coupling[i][j]):
            return False
    curvature = matrix(lambda i,j: coefficient_pair(x,x,i,j)-coefficient_pair(w,d,i,j))
    for sign in (-1,1):
        if not triple_transport(n,lambda i,j,k:
                coefficient_triple(b,curvature,i,j,k)
                +sign*coefficient_triple(x,coupling,i,j,k)):
            return False
    return True


def interval_lc(row):
    first = next(i for i,c in enumerate(row) if c)
    return min(row[first:])>0 and all(y*y>=x*z for x,y,z in zip(row,row[1:],row[2:]))


@cache
def end_certificate(pair):
    absorb = next(i for i in range(65) if all(interval_lc(pad(row,i)) for row in pair))
    extra = next(i for i in (0,2,4,8,12,16,24,32,40,48,56,64,80,96,128)
                 if check_direction(pair,i))
    return extra,absorb


def check_cross(left,right,extra):
    w,b,c,h = (pad(convolution(left[p],right[q]),extra+2)
               for p,q in ((0,0),(1,0),(0,1),(1,1)))
    n = len(w)
    assert len(b)==len(c)==len(h)==n
    return all(pair_transport(n,lambda i,j:
               (1+4*sign)*coefficient_pair(b,c,i,j)-4*sign*coefficient_pair(w,h,i,j))
               for sign in (-1,1))


def get_padding(left,a,right):
    p,q = (tuple(map(tuple,v)) for v in (left_distance(left,a),right_distance(right)))
    ep,ip = end_certificate(p)
    eq,iq = end_certificate(q)
    minimum = max(ep+iq,eq+ip,max(check_local_rows(left,a,right)))
    return next(minimum+step for step in (0,8,16,32,64,128)
                if check_cross(p,q,minimum+step))


def direct_table(left,a,right,r):
    return tables(left+((a,r),)+right) if a else right_gap_table(r,right)


def check_strip(left,a,right,last):
    old,middle,recent = [direct_table(left,a,right,r)[0] for r in (27,28,29)]
    total = size(left)+size(right)+(a+1 if a else 0)
    outer_rank = a+sum(n+s-s//3 for n,s in left+right)
    for r in range(27,last+1):
        n = outer_rank+r-r//3
        if r<30:
            current = (old,middle,recent)[r-27]
        else:
            current = {}
            for marks in BITS:
                one = recent[marks]+[0,0,0]
                two = [0]+middle[marks]+[0,0,0]
                three = [0,0]+old[marks]+[0,0,0]
                row = [x+y+z for x,y,z in zip(one,two,three)]
                assert not any(row[n+3:])
                current[marks] = row[:n+3]
            old,middle,recent = middle,recent,current
        assert checked_box(current,n),(left,a,right,r)
        if r in (30,last):
            ref,ref_n = direct_table(left,a,right,r)
            assert n==ref_n and current==ref
        if r==last:
            # A near-minimum, central, and all-selected rank of the exact formula.
            assert total+r>=n
            compare_formula(left,a,right,r,current,n)
    return last-26


def main():
    _,_,failures = certify_words()
    tails = sorted(set().union(*failures))
    starts = [()]+[w for w in tails if w and w[-1][1] and not close_left(w)]
    assert len(starts)==5 and len(tails)==25
    blocks = checks = max_extra = largest = 0
    for left,a,right in remaining_families(starts,tails):
        extra = get_padding(left,a,right)
        outside = size(left)+size(right)+(a+1 if a else 0)
        last = max(117,3*(outside+3+extra))
        checks += check_strip(left,a,right,last)
        blocks += 1
        largest = max(largest,last)
        max_extra = max(max_extra,extra)
        tables.cache_clear()
        if blocks%100==0:
            print(blocks,'families passed',flush=True)
    assert blocks==549 and end_certificate.cache_info().currsize==47
    print(blocks,'all-length certificates;',checks,'finite lengths;',
          'maximum padding',max_extra,'largest direct length',largest,flush=True)


if __name__=='__main__':
    main()
