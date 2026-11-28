"""Exact certificates for a marked gap of every length, using log-concave slot counts."""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, permutations

from moment_gap_factors import BITS, check_factor, gap_table

# Doubled values of the high and low boundary weights. The first pair handles
# any gap, the others serve as independent checks of the same argument.
PAIRS = ((7,-2),(18,-14),(4,-2))
JUMP = [0,1,1,1]


def convolution(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j]+=v*w
    return c


def endpoints(pair):
    high,low=pair
    return ([0,high-2,high-2,high], [0,2-low,2-low,-low])


def multiply_monomials(a,b):
    product=Counter()
    for i,v in a.items():
        for j,w in b.items():
            product[tuple(sorted(i+j))]+=v*w
    return product


def hessian_minors(left,right,extra=0,one_mark=False):
    @cache
    def entry(t,p,q):
        if p>1 or q>1: return {}
        s=convolution(left[p],right[q])
        for _ in range(2+extra-t):
            s=convolution(s,JUMP)
        return {(i,):v for i,v in enumerate(s) if v}

    for p,q in (BITS if not one_mark else ((0,0),(1,0))):
        available=[1]+([2] if not p else [])+([3] if not q and not one_mark else [])
        for count in range(1,len(available)+1):
            for cols in combinations(available,count):
                ids=(0,)+cols
                det=Counter()
                for perm in permutations(ids):
                    inversions=sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
                    term={(): (-1)**(count+inversions)}
                    for i,j in zip(ids,perm):
                        term=multiply_monomials(term,entry((i==1)+(j==1),
                            p+(i==2)+(j==2),q+(i==3)+(j==3)))
                    det.update(term)
                yield (p,q,ids),{k:v for k,v in det.items() if v}


def dominates_product(balanced,spread):
    return (sum(balanced)==sum(spread) and
            all(sum(balanced[:i])>=sum(spread[:i]) for i in range(1,len(spread))))


def certify_transport(terms):
    positive={p:v for p,v in terms.items() if v>0}
    negative={n:-v for n,v in terms.items() if v<0}
    need=sum(negative.values())
    if not need: return 0
    graph=defaultdict(dict)
    def link(i,j,cap):
        graph[i][j]=cap
        graph[j][i]=0
    for p,v in positive.items():
        link('source',p,v)
        for n in negative:
            if dominates_product(p,n): link(p,n,need)
    for n,v in negative.items():
        link(n,'sink',v)
    # Blocking flows on consecutive breadth-first levels. The certificate
    # extracted below also verifies the result without relying on maximality.
    while True:
        level={'source':0}
        queue=deque(['source'])
        while queue:
            i=queue.popleft()
            for j,cap in graph[i].items():
                if cap and j not in level:
                    level[j]=level[i]+1
                    queue.append(j)
        if 'sink' not in level: break
        paths={i:[j for j in graph[i] if level.get(j)==depth+1]
               for i,depth in level.items()}
        def send(i,cap):
            if i=='sink': return cap
            while paths[i]:
                j=paths[i][-1]
                moved=send(j,min(cap,graph[i][j])) if graph[i][j] else 0
                if moved:
                    graph[i][j]-=moved
                    graph[j][i]+=moved
                    return moved
                paths[i].pop()
            return 0
        while send('source',need): pass
    sent=Counter()
    received=Counter()
    edges=0
    for p in positive:
        for n in negative:
            amount=graph[n].get(p,0)
            if amount:
                assert amount>0 and dominates_product(p,n)
                sent[p]+=amount
                received[n]+=amount
                edges+=1
    assert all(sent[p]<=v for p,v in positive.items())
    assert all(received[n]==v for n,v in negative.items())
    return edges


def compare_slot_formula(pair):
    end=endpoints(pair)
    cases=0
    for r in range(1,47):
        table=gap_table(r,pair,pair)
        for k in range(1,r+1):
            for p,q in BITS:
                row=convolution(end[p],end[q])
                for _ in range(k-1):
                    row=convolution(row,JUMP)
                expected=row[r+1] if r+1<len(row) else 0
                assert table[p,q][r-k]==expected,(r,k,p,q)
                cases+=1
    return cases


if __name__=='__main__':
    for pair in PAIRS:
        edges=minors=0
        for label,det in hessian_minors(endpoints(pair),endpoints(pair)):
            by_degree=defaultdict(dict)
            for indices,coeff in det.items():
                by_degree[sum(indices)][indices]=coeff
            for group in by_degree.values():
                edges+=certify_transport(group)
            minors+=1
        first=3 if pair==(4,-2) else 1
        assert all(check_factor(gap_table(r,pair,pair)) for r in range(first,9))
        comparisons=compare_slot_formula(pair)
        print(pair, 'shortest certified length',first,';',minors,'minors,',
              edges,'positive transport entries,',comparisons,'word-DP comparisons')
