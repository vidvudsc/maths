"""Check a 2,882-vertex counterexample by contracting the edge between its hubs."""
from direct_check import peaks

def check():
    edges = [(0, 1)]
    n = 2
    for hub in (0, 1):
        for _ in range(180):
            branch = n
            edges.append((hub, branch))
            edges.extend((branch, leaf) for leaf in range(n+1, n+8))
            n += 8
    # Merge 1 into 0, discard the joining edge, and renumber consecutively.
    def merge(vertex):
        return 0 if vertex < 2 else vertex-1
    contracted = [(merge(u),merge(v)) for u,v in edges if merge(u)!=merge(v)]
    before, after = peaks(edges,n), peaks(contracted,n-1)
    print(n, before, n-1, after)
    assert len(before)==len(after)==1 and abs(before[0]-after[0])==2
    return before[0],after[0]

if __name__=='__main__':
    check()
