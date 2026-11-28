"""Finite certificate for arbitrary double brooms. Python 3.10+, standard library."""
from collections import Counter
from functools import cache
from itertools import product


@cache
def omission_counts(left, right, bare):
    """Enumerate all vertex subsets using the actual closed neighborhoods."""
    centers = (0, bare + 1)
    n = bare + 2 + left + right
    balls = [1 << i for i in range(n)]
    edges = [(i, i + 1) for i in range(bare + 1)]
    first = bare + 2
    for center, number in zip(centers, (left, right)):
        edges.extend((center, i) for i in range(first, first + number))
        first += number
    for i, j in edges:
        balls[i] |= 1 << j
        balls[j] |= 1 << i
    counts = [0] * (n + 1)
    for selected in range(1 << n):
        if all(selected & ball for ball in balls):
            counts[n - selected.bit_count()] += 1
    return counts


@cache
def determinant(left, right, bare, compare_lengths):
    p = omission_counts(left, right, bare + int(compare_lengths))
    q = [0] + omission_counts(left, right, bare)
    values = Counter()
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            values[i, j] += a * b
            values[j, i] -= a * b
    return values


# Operators are polynomials in E (advance one leaf), y, z.
def multiply(op, other):
    terms = Counter()
    for (e, y, z), c in op.items():
        for (f, u, v), d in other.items():
            terms[e+f, y+u, z+v] += c * d
    return {key: c for key, c in terms.items() if c}


identity = {(0, 0, 0): 1}
difference = {(1, 0, 0): 1, (0, 0, 0): -1}
operators = (
    identity,
    difference,
    multiply(difference, {**difference, (0, 1, 0): -1, (0, 0, 1): -1}),
    multiply(multiply(difference, {**difference, (0, 1, 0): -1}),
             {**difference, (0, 0, 1): -1}),
)


def check_seed(bare, compare_lengths, left_operator, right_operator):
    result = Counter()
    for (e, y, z), c in operators[left_operator].items():
        for (f, u, v), d in operators[right_operator].items():
            source = determinant(1 + e, 1 + f, bare, compare_lengths)
            for (i, j), value in source.items():
                result[i+y+u, j+z+v] += c * d * value
    for (i, j), value in result.items():
        if value != -result[j, i] or (i < j and value < 0):
            raise ArithmeticError((bare, compare_lengths, left_operator,
                                   right_operator, i, j, value))


if __name__ == "__main__":
    count = 0
    for compare_lengths, lengths in ((False, (2, 3)), (True, (2, 3, 4))):
        for bare in lengths:
            for i, j in product(range(4), repeat=2):
                check_seed(bare, compare_lengths, i, j)
                count += 1
    print(f"All {count} skew-polynomial certificates passed.")
    print(f"{omission_counts.cache_info().currsize} seed graphs counted by direct subset enumeration.")
