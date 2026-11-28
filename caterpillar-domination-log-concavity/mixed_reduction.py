"""Reduce the mixed-gap question to finitely many one-parameter marked blocks."""
from functools import cache
from arbitrary_gap_factors import JUMP, convolution
from bounded_four_gaps import BITS, DEN, HIGH, LOW, certify_tables_axis, tables
from short_gap_words import certify_words, close_left
from latent_gaps import quick_test


def left_axis(left,base):
    # End directly at the central support with a strong support mark. The
    # zero outgoing gap in tables() ignores the dummy neighboring status, so
    # its q=0 column carries the same constant multiplier on the two states.
    word=left+((base,0),)
    selected,n=tables(word,(len(left),1))
    omitted,_=tables(word,(len(left),0))
    u={(p,q):[DEN*v for v in selected[p,0]] for p,q in BITS}
    v={(p,q):[(40,-20)[q]*c for c in omitted[p,0]] for p,q in BITS}
    if left:
        def close_initial(f):
            return {(p,q):[(DEN-LOW)*a+(HIGH-DEN)*b for a,b in zip(f[0,q],f[1,q])]
                    for p,q in BITS}
        u,v=close_initial(u),close_initial(v)
    return certify_tables_axis(u,v,n)


def right_gap_table(r,tail):
    # This block starts with a gap and has gap-type marks at both ends.
    from moment_gap_factors import gap_counts
    n=r-r//3+sum(a+s-s//3 for a,s in tail)
    radix=1<<(r+sum(a+s+1 for a,s in tail)+20)
    def packed(poly):
        result=0
        for v in reversed(poly): result=result*radix+v
        return result
    def matrix(length):
        return [packed(gap_counts(length,s,t)) for s,t in ((1,1),(1,0),(0,0))]
    A,B,C=matrix(r)
    f={}
    for p,(alpha,beta) in enumerate(((40,-20),(20,20))):
        u,v=alpha*A+beta*B,alpha*B+beta*C
        for a,s in tail:
            u*=(1+radix)**a
            v*=radix
            x,y,z=matrix(s)
            u,v=u*x+v*y,u*y+v*z
        for q,value in enumerate((HIGH*u-DEN*v,-LOW*u+DEN*v)):
            row=[]
            for _ in range(n+3):
                c=(value+radix//2)%radix-radix//2
                row.append(c)
                value=(value-c)//radix
            assert value==0
            f[p,q]=row
    return f,n

def checked_box(f,n):
    return all(min(row[:n+1])>0 and not any(row[n+1:]) for row in f.values()) and quick_test(f,n)


def remaining_families(starts,tails):
    for left in starts:
        base=2 if left else 18
        assert left_axis(left,base),left
        for a in range(1,base):
            for right in tails:
                yield left,a,right
    # The empty right-hand standalone gap already has an all-length certificate.
    for right in tails:
        if right: yield (),0,right


def size(word):
    return sum(a+1+r for a,r in word)


def trim(row):
    while row and not row[-1]: row.pop()
    return row


def substitute_jump(row):
    value=[]
    for c in reversed(trim(list(row))):
        value=convolution(value,JUMP) if value else [0]
        value[0]+=c
    return value


def distance_end(active,absent):
    positive=convolution(substitute_jump(active),JUMP)
    negative=convolution(substitute_jump(absent),[0,1,1])
    result=[0]*max(len(positive),len(negative))
    for row in (positive,negative):
        for i,v in enumerate(row): result[i]+=v
    return trim(result)


@cache
def left_distance(left,a):
    if not a: return ([0,20,20,40],[0,40,40,20])
    word=left+((a,0),)
    pos,_=tables(word,(len(left),1))
    neg,_=tables(word,(len(left),0))
    scale=HIGH-DEN
    output=[]
    for p in (0,1):
        assert all(v%scale==0 for row in (pos[p,0],neg[p,0]) for v in row)
        output.append(distance_end([v//scale for v in pos[p,0]],[v//scale for v in neg[p,0]]))
    return output


@cache
def right_distance(word):
    if not word: return ([0,16,16,36],[0,21,21,1])
    pos,_=tables(word,(0,1))
    neg,_=tables(word,(0,0))
    output=[]
    for q in (0,1):
        assert all(v%DEN==0 for v in pos[0,q]) and all(v%HIGH==0 for v in neg[0,q])
        output.append(distance_end([v//DEN for v in pos[0,q]],[v//HIGH for v in neg[0,q]]))
    return output


def check_local_rows(left,a,right):
    P,Q=left_distance(left,a),right_distance(right)
    outer_maximum=sum(n+r-r//3 for n,r in left+right)+a
    common_support=(2,3*outer_maximum+6)
    for p,q in BITS:
        row=convolution(P[p],Q[q])
        for extra in range(25):
            first=next(j for j,v in enumerate(row) if v)
            if min(row[first:])>0 and all(b*b>=x*c for x,b,c in zip(row,row[1:],row[2:])):
                break
            row=convolution(row,JUMP)
        else: raise AssertionError(('composition kernel',left,a,right,p,q))
        # Strip the minimum/maximum shifts to compare original endpoint degrees.
        bounds=(first-extra,len(row)-1-3*extra)
        assert common_support==bounds
        yield extra


def compare_formula(left,a,right,r,f,n):
    outside=size(left)+size(right)+(a+1 if a else 0)
    P,Q=left_distance(left,a),right_distance(right)
    total=outside+r
    # Test at a rank near the minimum, in the interior, and at the all-selected end.
    for K in sorted({outside+3,max(outside+3,(total+outside)//2),total}):
        power=[1]
        for _ in range(K-outside-1): power=convolution(power,JUMP)[:r+2]
        for p,q in BITS:
            end=convolution(P[p],Q[q])
            v=sum(c*power[r+1-i] for i,c in enumerate(end) if 0<=r+1-i<len(power))
            expected=f[p,q][total-K] if 0<=total-K<=n else 0
            assert v==expected,(left,a,right,r,K,p,q)


if __name__=='__main__':
    _,_,families=certify_words()
    tails=sorted(set().union(*families))
    starts=[()]+[word for word in tails if word and word[-1][1] and not close_left(word)]
    count=checks=padding=0
    for left,a,right in remaining_families(starts,tails):
        outside=size(left)+size(right)+(a+1 if a else 0)
        extra=max(check_local_rows(left,a,right))
        padding=max(padding,extra)
        limit=max(117,3*(outside+3+extra))
        for r in range(27,limit+1):
            if a:
                f,n=tables(left+((a,r),)+right)
            else:
                f,n=right_gap_table(r,right)
            assert checked_box(f,n),(left,a,right,r)
            if r==limit: compare_formula(left,a,right,r,f,n)
            checks+=1
        tables.cache_clear()
        count+=1
    assert count==549
    print(count,'one-parameter families;',checks,'finite mixed-block tests; maximum kernel padding',padding)
