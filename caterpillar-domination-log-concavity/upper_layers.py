"""Certify the extension bound for the last five interior ranks at finite orders."""
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def bound(n, t):
    triple_fail = 3*choose(n-3, t-2)
    triple_invalid = choose(n-3, t-3)
    costs = [0, (t+2)*triple_fail + (n+1)*triple_invalid]
    for leaves in range(1, n):
        outside = n-leaves-1
        invalid = choose(n-1, t-1) - choose(outside, t-1)
        failures = leaves*choose(outside, t-1) + choose(n-1, t) - choose(outside, t)
        costs.append((t+2)*failures + (n+1)*invalid)

    largest = [0]
    for order in range(1, n+1):
        largest.append(max(largest[order-size] + costs[size] for size in range(1, order+1)))
    return largest[n], (n+1)*choose(n, t)


if __name__ == "__main__":
    cases = 0
    for t in range(5):
        for n in range(37, 3*(t+2)**2):
            score, cap = bound(n, t)
            assert score < cap, (n, t, score, cap)
            cases += 1
    assert bound(37, 4) == (2508080, 2509710)
    print(f"{cases} rank/order comparisons passed; at n=37, t=4: 2508080 < 2509710")
