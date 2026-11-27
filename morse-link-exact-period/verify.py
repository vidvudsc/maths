"""Verify the base calculations and independently test the shift congruence."""
from itertools import accumulate
from operator import mul


def unrestricted_counts(limit):
    """Use integer walk weights, without a modulus or a height truncation."""
    row = [1]
    counts = [1]
    for step in range(1, 2 * limit + 1):
        following = [0] * (len(row) + 1)
        for height, count in enumerate(row):
            following[height + 1] += (2 * height + 1) ** 2 * count
            if height:
                following[height - 1] += count
        row = following
        if step % 2 == 0:
            counts.append(row[0])
    return counts


def multiply(left, right, modulus):
    columns = list(zip(*right))
    return [[sum(a * b for a, b in zip(row, column)) % modulus
             for column in columns] for row in left]


def walk_residue(n, modulus):
    """Binary powering of the original one-step matrix at the mandatory-weight cutoff."""
    weights = ((2 * h + 1) ** 2 for h in range(modulus))
    size = next(h for h, product in enumerate(accumulate(weights, mul), start=1)
                if product % modulus == 0)
    matrix = [[0] * size for _ in range(size)]
    for h in range(size - 1):
        matrix[h][h + 1] = (2 * h + 1) ** 2
        matrix[h + 1][h] = 1
    state = [[1] + [0] * (size - 1)]
    steps = 2 * n
    while steps:
        if steps % 2:
            state = multiply(state, matrix, modulus)
        steps //= 2
        if steps:
            matrix = multiply(matrix, matrix, modulus)
    return state[0][0]


def main():
    matrix = [[1, 9, 0], [1, 34, 1225], [0, 1, 49]]
    rows = [[1, 0, 0]]
    for _ in range(19):
        rows.append(multiply([rows[-1]], matrix, 729)[0])
    for k in range(3):
        shift = 2 * 3 ** k
        scale = 3 ** (k + 3)
        assert [(a - b) % (3 * scale) for a, b in zip(rows[1 + shift], rows[1])] == [0, scale, scale]
    assert multiply([[0, 1, 1], [1, 2, 2]], matrix, 3) == [[1, 2, 2], [0, 1, 1]]
    counts = unrestricted_counts(140)
    assert counts[:3] == [1, 1, 10]
    for k in range(4):
        shift = 2 * 3 ** k
        scale = 3 ** (k + 3)
        for n in range(1 if k < 3 else shift, len(counts) - shift):
            assert (counts[n + shift] - counts[n]) % (3 * scale) == (0 if n % 2 else scale)
    print("The base rows, their two-cycle, and unrestricted integer checks passed.")
    for k in range(13):
        shift = 2 * 3 ** k
        scale = 3 ** (k + 3)
        for n in (shift, shift + 1, 10 ** 14 + 100, 10 ** 14 + 101):
            difference = walk_residue(n + shift, 3 * scale) - walk_residue(n, 3 * scale)
            assert difference % (3 * scale) == (0 if n % 2 else scale)
    print("Independent matrix checks passed for k = 0 through 12, at both parities.")


if __name__ == "__main__":
    main()
