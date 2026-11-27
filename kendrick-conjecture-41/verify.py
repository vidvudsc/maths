"""Check every n >= 2 by integer affine arithmetic, then construct Y(36,10) directly."""
from collections import defaultdict

# Each family coordinate is (value at n=2, slope in t=n-2).
FAMILY = {
    "S": ((0,0),(0,0)), "Z": ((0,0),(0,0)),
    "P": ((7,5),(59,25)), "Q": ((32,10),(58,20)),
    "R": ((5,5),(31,15)), "T": ((4,0),(56,20)), "M": ((63,25),(63,25)),
}
REFERENCE = {"S": (0,0), "Z": (0,0), "P": (9,8), "Q": (1,4),
             "R": (5,8), "T": (1,0), "M": (9,9)}
for label in ("P", "Q", "R", "T"):
    FAMILY[label+"'"] = FAMILY[label][::-1]
    REFERENCE[label+"'"] = REFERENCE[label][::-1]


def at(affine, t):
    return affine[0] + t*affine[1]


def candidate(label, u, v, t):
    a,b = [at(x,t) for x in FAMILY[label]]
    g,k = 77+30*t, 64+25*t
    H = 6*a+v
    d = k*u-H+5*b
    L = 6*d+u
    C = L+a-k*v
    floor_digit = int(label == "S")  # no zero outer digits
    margins = (H-5*floor_digit, 5*(g-1)-H, L-5*floor_digit,
               5*(g-1)-L, C, 5*(k-1)-C, d, k-1-d)
    return (C,d,L,H), margins


def parametric_edges():
    edges = {s:set() for s in FAMILY}
    for s in FAMILY:
        for u in range(-4,7):
            for v in range(-4,7):
                at0, margins0 = candidate(s,u,v,0)
                at1, margins1 = candidate(s,u,v,1)
                deltas = [y-x for x,y in zip(at0,at1)]
                # All expressions returned by candidate are affine. The three
                # scaled quantities must be divisible by 5 at an integer edge.
                scaled = (0,2,3)
                assert all(deltas[i]%5 == 0 for i in scaled)
                if any(at0[i]%5 for i in scaled):
                    continue
                slopes = [y-x for x,y in zip(margins0,margins1)]
                if any(x<0 and m<=0 for x,m in zip(margins0,slopes)):
                    continue
                assert all(x>=0 and m>=0 for x,m in zip(margins0,slopes))
                target = ((at0[0]//5,deltas[0]//5),(at0[1],deltas[1]))
                matches = [j for j in FAMILY if j!="S" and FAMILY[j]==target]
                assert len(matches)==1
                edges[s].add(matches[0])

    # Distinct ordinary named states cannot coincide at any nonnegative t.
    ordinary = [s for s in FAMILY if s != "S"]
    for i,s in enumerate(ordinary):
        for j in ordinary[i+1:]:
            assert any((b-a)*(d-c)>=0 and b!=a
                       for (a,c),(b,d) in zip(FAMILY[s],FAMILY[j]))
    return edges


def concrete_edges(g,k):
    """Use the original two column equations with independent digit enumeration."""
    pending = [None]
    edges = {}
    while pending:
        src = pending.pop()
        if src in edges:
            continue
        a,b = src or (0,0)
        edges[src] = set()
        for low in range(int(src is None),g):
            d,high = divmod(k*low+b,g)
            c = low+g*a-k*high
            if 0<=c<k and 0<=d<k and (src is not None or high):
                edges[src].add((c,d))
                pending.append((c,d))
    return edges


def reachable(edges, start):
    seen = set()
    todo = list(start)
    while todo:
        s = todo.pop()
        if s not in seen:
            seen.add(s)
            todo.extend(edges[s])
    return seen


def check():
    if not __debug__:
        raise RuntimeError("Rerun Python with assertions enabled.")
    edges = parametric_edges()
    for g,k,coords in [(36,10,REFERENCE)] + [
        (77+30*t,64+25*t,{s:tuple(at(x,t) for x in pair) for s,pair in FAMILY.items()})
        for t in (0,1,8,100)]:
        labels = {s:(None if s=="S" else p) for s,p in coords.items()}
        assert {labels[s]:{labels[j] for j in js} for s,js in edges.items()} == concrete_edges(g,k)
    assert reachable(edges, ["S"]) == set(edges)
    reverse = defaultdict(set)
    for s,js in edges.items():
        for j in js:
            reverse[j].add(s)
    even = {s for s,(a,b) in FAMILY.items() if s!="S" and a==b}
    odd = {s for s in FAMILY if s!="S" and any(FAMILY[j]==FAMILY[s][::-1] for j in edges[s])}
    assert even == {s for s,(a,b) in REFERENCE.items() if s!="S" and a==b}
    assert odd == {s for s in REFERENCE if s!="S" and any(
        REFERENCE[j]==REFERENCE[s][::-1] for j in edges[s])}
    assert reachable(reverse,even|odd)==set(edges)
    return edges, even, odd


if __name__ == "__main__":
    edges,even,odd = check()
    print(f"Verified {len(edges)} states and {sum(map(len, edges.values()))} directed edges.")
    for s,js in edges.items():
        print(s, "->", ", ".join(sorted(js)))
    print("Even pivots:", sorted(even), "Odd pivots:", sorted(odd))
