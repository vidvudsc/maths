"""Exhaust the four-differing-feature certificate with integer matrix products."""
from itertools import product

VECTORS = ((1, 0), (1, 1))
MATRICES = (
    (1, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0),
    (1, 1, 1, 0), (1, 1, 1, 1), (1, 0, 0, 1),
)


def times(row, matrix):
    a, b = row
    p, q, r, s = matrix
    return a*p + b*r, a*q + b*s


def certify_four():
    pairs = tuple(product(VECTORS, repeat=2))
    blocks = tuple(product(MATRICES, repeat=2))
    cases = ties = 0
    for left, first, second, right in product(pairs, blocks, blocks, pairs):
        weights = []
        for a, b, c, d in product(range(2), repeat=4):
            p, q = times(times(left[a], first[b]), second[c])
            weights.append(p*right[d][0] + q*right[d][1])
        layers = [0]*5
        for i, value in enumerate(weights):
            layers[i.bit_count()] += value*weights[15-i]
        assert layers[2] >= layers[1], (left, first, second, right, layers)
        ties += layers[2] == layers[1]
        cases += 1
    return cases, ties


if __name__ == "__main__":
    cases, ties = certify_four()
    print(f"{cases} four-feature certificates passed, including {ties} ties")
