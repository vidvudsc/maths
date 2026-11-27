"""Two exact checks of Gao–Gu Conjecture 4.7 at modulus 3**7."""
from collections import defaultdict

MODULUS = 3**7
PERIOD = 2*3**4


def exact_count(n):
    """Unrestricted weighted Dyck paths; keep full integers at all heights."""
    weights = {0: 1}
    for step in range(2*n):
        remaining = 2*n-step-1
        following = defaultdict(int)
        for height, value in weights.items():
            if height+1 <= remaining:
                following[height+1] += value*(2*height+1)**2
            if height:
                following[height-1] += value
        weights = following
    return weights[0]


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) % MODULUS for col in columns]
            for row in a]


def power(matrix, n):
    result = [[int(i == j) for j in range(4)] for i in range(4)]
    while n:
        if n % 2:
            result = multiply(result, matrix)
        matrix = multiply(matrix, matrix)
        n //= 2
    return result


if __name__ == '__main__':
    matrix = [[1,9,0,0], [1,34,1225,0], [0,1,130,1053], [0,0,1,290]]
    assert [exact_count(i) for i in range(5)] == [1,1,10,325,22150]
    for n, expected in [(1,1), (163,730)]:
        assert exact_count(n) % MODULUS == power(matrix,n)[0][0] == expected
        print(f"L({n}) mod {MODULUS} = {expected}")
    assert 163-1 == PERIOD
    assert power(matrix,2)[0] == power(matrix,2+PERIOD)[0] == [10,315,90,0]
    # The smaller candidates 162/2 and 162/3 already fail in the periodic tail.
    for divisor in [2,3]:
        assert power(matrix,2+PERIOD//divisor)[0][0] != 10
    print("The exact period from n=2 is 162.")
    for r in range(3, 7):
        modulus = 3**r
        period = 2*3**(r-3)
        assert [v % modulus for v in power(matrix, 1+period)[0]] == matrix[0]
        for prime in [2,3]:
            if period % prime == 0:
                assert power(matrix, 2+period//prime)[0][0] % modulus != 10
    print("From n=1 the least periods modulo 27, 81, 243, 729 are 2, 6, 18, 54.")
