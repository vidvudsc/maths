"""Independent checks of the four identities and the counting argument."""
from functools import cache
from math import comb, factorial


def b1(n):
    return (n - (1 << (n.bit_length() - 1))).bit_length() if n else 0


def b2(n):
    if not n:
        return 0
    i = b1(3 * (1 << (n.bit_length() - 1)) - n - 1)
    return n + (1 << (i - 1) if i else 0)


@cache
def p(n, k):
    if not n or k == 1:
        return int((n == 0 and k < 3) or (k == 1 and n > 0))
    top = n.bit_length() - 1
    lower = n - (1 << top)
    return ((lower.bit_count() + 2) * p(lower, k - 1) * (top - b1(n) + 1)
            + p(b2(lower), k))


@cache
def a(n):
    if n == 0:
        return 1
    q = n // 2
    return a(q) if n % 2 else a(q) + a(q - (q & -q))


def flags(n):
    positions = [e for e in range(n.bit_length()) if n & (1 << e)]
    return (0, *(e - j for j, e in enumerate(positions)))


def count_flags(caps):
    # Distribution of the last coordinate of a weakly increasing tuple.
    counts = [1]
    for cap in caps:
        running = 0
        following = []
        for i in range(cap + 1):
            if i < len(counts):
                running += counts[i]
            following.append(running)
        counts = following
    return sum(counts)


def verify():
    levels = 12
    total = [0] * (levels + 1)
    by_weight = {}
    for n in range(1 << levels):
        h = n.bit_count()
        row = [p(n, h + 3 - k) for k in range(1, h + 3)]
        assert row[0] == factorial(h + 1) * a(n)
        assert sum((-1)**k * v for k, v in enumerate(row)) == 0
        for m in range(9):
            w = a((1 << m) * (2 * n + 1))
            assert w == count_flags(tuple(m + s for s in flags(n)))
            assert sum(v * m**i for i, v in enumerate(row)) == factorial(h + 1) * w
            for level in range(n.bit_length(), levels + 1):
                key = (level, h, m)
                by_weight[key] = by_weight.get(key, 0) + w
        for level in range(n.bit_length(), levels + 1):
            total[level] += sum(row)
    for (level, h, m), value in by_weight.items():
        assert (h + 1) * value == (m + 1) * comb(level, h) * comb(level + m + 1, h)
    previous, current = 0, 1
    for level, value in enumerate(total):
        assert value == 2 * current
        partial_injections = sum(factorial(h) * comb(level, h) * comb(level + 2, h)
                                 for h in range(level + 1))
        assert current == partial_injections
        previous, current = current, (2 * level + 4) * current - level * (level + 2) * previous
    print("Checked all four identities for 4,096 rows, evaluation points 0 through 8,")
    print("and every aggregate for binary lengths 0 through 12.")


if __name__ == "__main__":
    verify()
