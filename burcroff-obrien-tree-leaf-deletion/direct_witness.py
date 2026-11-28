"""Compute every coefficient using the differential identity H (H^t)'=t H' H^t."""
from math import comb
from certificate import tree_counts


def add(p,q):
    n=max(len(p),len(q))
    return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(n)]


def power(row,t):
    zero=next(i for i,x in enumerate(row) if x)
    base=row[zero:]
    result=[base[0]**t]
    for j in range(1,(len(base)-1)*t+1):
        total=sum(((t+1)*i-j)*base[i]*result[j-i] for i in range(1,min(j,len(base)-1)+1))
        d,r=divmod(total,j*base[0])
        assert r==0 and d>=0
        result.append(d)
    return [0]*(zero*t)+result


def tree_rows(k,t):
    selected_child=[0]+[comb(k,j) for j in range(k+1)]
    absent_child=[0]*k+[1]
    active=[0]+add(selected_child,absent_child)
    valid=add(active,selected_child)
    full=add(valid,absent_child)
    active=[0]+power(full,t)
    valid=power(valid,t)
    excluded=power(selected_child,t)
    small=add(active,add(valid,[-v for v in excluded]))
    large=add(add(active,[0]+active),[0]+valid)
    for row,expected in zip((small,large),tree_counts(k,t)):
        assert (sum(row),sum(i*c for i,c in enumerate(row)))==expected
    return small,large


def mode(row):
    peak=max(row)
    j=row.index(peak)
    assert all(x<=y for x,y in zip(row[:j],row[1:j+1]))
    assert all(x>=y for x,y in zip(row[j:],row[j+1:]))
    return j,len(row)-1-row[::-1].index(peak)


def append_star(row,leaves):
    base=[0]+[comb(leaves,j) for j in range(leaves+1)]
    base[leaves]+=1
    out=[0]*(len(row)+len(base)-1)
    for j,x in enumerate(base):
        if x:
            for i,y in enumerate(row):
                out[i+j]+=x*y
    return out


def witness_rows():
    small,large=tree_rows(9,1024)
    for _ in range(19):
        small,large=append_star(small,6),append_star(large,6)
    return small,large


if __name__=='__main__':
    for row,expected in zip(witness_rows(),(6227,6229)):
        assert mode(row)==(expected,expected)
        print(len(row)-1,'vertices; unique mode',expected,'; all ranks unimodal')
