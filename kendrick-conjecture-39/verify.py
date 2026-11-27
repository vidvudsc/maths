"""Exact polynomial certificates for every row of the carry transition table."""
from sympy import Poly, ZZ, symbols

t = symbols("t")
n = t + 3
g = n**2 - 1
k = g - n
A = n - 2
B = n*A
C = B+A
# Names distinguish the initial node from the ordinary zero-carry node.
states = {"S": (0, 0), "Z": (0, 0), "P": (0, B), "Q": (A, A),
          "R": (A, C), "T": (C, A), "U": (C, C), "V": (B, 0), "W": (B, B)}
# First (lower outgoing carry) edge; second increases d by B, low digit
# by k, and high digit by 1. The initial state's first edge is forbidden.
rows = {
    "S": ("Z", "P", 0, 0), "Z": ("Z", "P", 0, 0),
    "P": ("Q", "R", A, 0), "Q": ("V", "W", 0, A),
    "R": ("T", "U", A, A), "T": ("V", "W", 1, k+A),
    "U": ("T", "U", A+1, k+A), "V": ("Z", "P", 1, k),
    "W": ("Q", "R", A+1, k),
}


def polynomial(expression):
    return Poly(expression, t, domain=ZZ)


def equal(a, b):
    assert polynomial(a-b).is_zero


def nonnegative(expression):
    # Nonnegative coefficients suffice on every real t >= 0.
    assert all(c >= 0 for c in polynomial(expression).all_coeffs())


def reachable(edges, start):
    seen = set()
    todo = list(start)
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(edges[u])
    return seen


def check():
    equal(k*k-1, g*B)
    equal(k-1, C)
    for gap in (A, B-A, C-B, g-k, 2*B-C):
        nonnegative(gap-1)
    edges = {u: set() for u in states}
    for u, (first, second, low, high) in rows.items():
        a,b = states[u]
        nonnegative(B-1-states[first][1])
        equal(states[first][0], states[second][0])
        equal(states[second][1] - states[first][1], B)
        for i, v in enumerate((first, second)):
            c,d = states[v]
            l,h = low+i*k, high+i
            equal(k*l+b, h+g*d)
            equal(k*h+c, l+g*a)
            for carry in (a,b,c,d):
                nonnegative(carry)
                nonnegative(k-1-carry)
            for digit in (l,h):
                nonnegative(digit)
                nonnegative(g-1-digit)
            if u == "S" and i == 0:
                equal(l, 0)
                equal(h, 0)
                continue
            if u == "S":
                nonnegative(l-1)
                nonnegative(h-1)
            edges[u].add(v)

    assert reachable(edges, ["S"]) == set(states)
    # Since 0 < A < B < C, these four values are distinct for every t.
    def same(a, b):
        return polynomial(a-b).is_zero

    even = {u for u, (a,b) in states.items() if u != "S" and same(a,b)}
    odd = {u for u, (a,b) in states.items() if u != "S" and any(
        same(states[v][0], b) and same(states[v][1], a) for v in edges[u])}
    reverse = {v: {u for u in states if v in edges[u]} for v in states}
    assert reachable(reverse, even | odd) == set(states)
    print("All polynomial identities and bounds passed for n >= 3.")
    print("States:", len(states), "edges:", sum(map(len, edges.values())))
    print("Even pivots:", sorted(even), "odd pivots:", sorted(odd))


if __name__ == "__main__":
    check()
