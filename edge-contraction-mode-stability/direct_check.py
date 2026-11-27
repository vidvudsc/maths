"""Exact peak check on explicitly labelled trees. Requires gmpy2."""
from collections import Counter
from math import prod

from gmpy2 import mpz


def witness():
    # A pair (u, v) represents the undirected edge between labelled vertices.
    edges = []
    level = [0]
    next_label = 1
    for children in (15, 149, 6):
        next_level = []
        for parent in level:
            for _ in range(children):
                edges.append((parent, next_label))
                next_level.append(next_label)
                next_label += 1
        level = next_level
    return edges + [(0, next_label)], next_label


def peaks(edges, n):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert len(edges) == n - 1
    # Re-root at vertex 1 so this DP decomposes different subtrees from Lean.
    order = [1]
    parents = {1: None}
    for u in order:
        for v in adj[u]:
            if v not in parents:
                parents[v] = u
                order.append(v)
    assert len(order) == n  # connectivity plus the edge count certifies a tree

    # Strictly more than n bits per digit prevents all coefficient carries.
    width = (n+8)//8
    x = mpz(1) << (8*width)
    classes, states, kind = {}, [], {}
    for u in reversed(order):
        signature = tuple(sorted(kind[v] for v in adj[u] if v != parents[u]))
        if signature not in classes:
            groups = Counter(signature)
            absent = prod((sum(states[t]))**d for t, d in groups.items())
            present = x*prod(states[t][0]**d for t, d in groups.items())
            classes[signature] = len(states)
            states.append((absent, present))
        kind[u] = classes[signature]

    packed = sum(states[kind[1]])
    digits = packed.to_bytes((packed.bit_length()+7)//8, 'little')
    counts = [int.from_bytes(digits[i:i+width], 'little')
              for i in range(0, len(digits), width)]
    assert counts[:3] == [1, n, n*(n-1)//2 - len(edges)]
    peak = max(counts)
    return [k for k, count in enumerate(counts) if count == peak]


def check():
    edges, leaf = witness()
    assert [edge for edge in edges if leaf in edge] == [(0, leaf)]
    # Identify the pendant vertex with its parent and discard the resulting loop.
    merged = [(0 if u == leaf else u, 0 if v == leaf else v) for u, v in edges]
    contracted = [(u, v) for u, v in merged if u != v]
    before = peaks(edges, leaf+1)
    after = peaks(contracted, leaf)
    print(f"Before contraction: {leaf+1} vertices, maximizing sizes {before}")
    print(f"After contraction:  {leaf} vertices, maximizing sizes {after}")
    assert before == [6644] and after == [6642]


if __name__ == '__main__':
    check()
