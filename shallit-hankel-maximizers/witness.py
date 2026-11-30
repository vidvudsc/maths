"""Check the explicit order-20 ternary Hankel matrix using Python integers."""

WORD = "--+++---+-+0++++-++-++---+++-+-0----+--"
ORDER = 20


def determinant(matrix):
    rows = [row.copy() for row in matrix]
    previous = 1
    sign = 1
    for col in range(len(rows) - 1):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        if pivot is None:
            return 0
        if col != pivot:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            sign = -sign
        for i in range(col + 1, len(rows)):
            for j in range(col + 1, len(rows)):
                v = rows[col][col] * rows[i][j] - rows[i][col] * rows[col][j]
                rows[i][j], remainder = divmod(v, previous)
                assert remainder == 0
        previous = rows[col][col]
    return sign * rows[-1][-1]


def main():
    values = [{"+": 1, "-": -1, "0": 0}[c] for c in WORD]
    assert len(values) == 2 * ORDER - 1
    matrix = [[values[i+j] for j in range(ORDER)] for i in range(ORDER)]
    assert all(row.count(0) == 1 for row in matrix)
    for i, row in enumerate(matrix):
        for j, other in enumerate(matrix):
            assert sum(x*y for x, y in zip(row, other)) == (19 if i == j else 0)
    d = determinant(matrix)
    assert d == 19**10 == 6131066257801
    print(f"Gram matrix = 19 I, determinant = {d}")


if __name__ == "__main__":
    main()
