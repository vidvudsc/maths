"""Check both support-status transfer formulas against an independent tree recurrence."""
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tree-domination-unimodality"))
from caterpillars import brute, coefficients


@cache
def gap(r, left, right, omissions):
    counts = [0] * (r+1)
    for word in range(1 << r):
        augmented = (right << (r+1)) | (word << 1) | left
        if all(augmented & (7 << i) for i in range(r)):
            counts[r - word.bit_count() if omissions else word.bit_count()] += 1
    if omissions:
        return counts
    assert not any(counts[:r//3])
    return counts[r//3:]


def counts(leaves, gaps, omissions):
    n = sum(leaves) + len(leaves) + sum(gaps)
    radix = 1 << (n+1)
    def pack(poly):
        return sum(v << (i*(n+1)) for i, v in enumerate(poly))
    active = (1+radix)**leaves[0]
    absent = radix if omissions else radix**(leaves[0]-1)
    for a, r in zip(leaves[1:], gaps):
        pp, pm, mm = (pack(gap(r, p, q, omissions)) for p, q in ((1,1),(1,0),(0,0)))
        active, absent = ((1+radix)**a * (pp*active + pm*absent),
                          (radix if omissions else radix**(a-1)) * (pm*active + mm*absent))
    shift = 0 if omissions else len(leaves)+sum(r//3 for r in gaps)
    total = (active+absent) * radix**shift
    return [(total >> (k*(n+1))) & (radix-1) for k in range(n+1)]


def check(leaves, gaps):
    spine = [leaves[0]]
    for a, r in zip(leaves[1:], gaps):
        spine.extend([0]*r + [a])
    ordinary = coefficients(spine)
    assert counts(leaves, gaps, False) == ordinary
    assert counts(leaves, gaps, True) == ordinary[::-1]
    gamma = next(i for i, v in enumerate(ordinary) if v)
    assert gamma == len(leaves)+sum(r//3 for r in gaps)
    assert 2*ordinary[gamma+1] >= sum(leaves)*ordinary[gamma]
    assert all(b*b > a*c for a,b,c in zip(ordinary[gamma:],ordinary[gamma+1:],ordinary[gamma+2:]))
    if len(ordinary) <= 13:
        assert ordinary == brute(spine)


def boundary_witness():
    balls = [1 << i for i in range(13)]
    # Spine 0..10, leaves 11 and 12.
    for a,b in [(i,i+1) for i in range(10)] + [(0,11),(6,12)]:
        balls[a] |= 1 << b
        balls[b] |= 1 << a
    allowed, dominated = [0]*14, [0]*14
    for selection in range(1 << 13):
        if all(selection & ball for i,ball in enumerate(balls) if i != 10):
            j = 13-selection.bit_count()
            allowed[j] += 1
            if selection & balls[10]:
                dominated[j] += 1
    assert allowed[8:10] == [42,2] and dominated[8:10] == [19,1]


if __name__ == "__main__":
    cases = 0
    for h in range(1,5):
        for leaves in product((1,2,3),repeat=h):
            for gaps in product((0,1,2,4),repeat=h-1):
                check(leaves,gaps)
                cases += 1
    rng = Random(20261128)
    for _ in range(100):
        h = rng.randrange(2,19)
        check([rng.choice((1,2,4,16,40)) for _ in range(h)],
              [rng.randrange(7) for _ in range(h-1)])
        cases += 1
    boundary_witness()
    print(f"{cases} exact coefficient checks passed in both coordinates; boundary minor = -4")
