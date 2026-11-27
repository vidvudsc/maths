"""Verify the numerator of A069761 from the coin definition alone."""
from heapq import heappop, heappush
from math import comb

def largest_missing(n):
    coins = [comb(i+2,3) for i in range(n,n+4)]
    modulus = coins[0]
    distances = [None]*modulus
    distances[0] = 0
    queue = [(0,0)]
    while queue:
        total,residue = heappop(queue)
        if total != distances[residue]:
            continue
        for coin in coins[1:]:
            candidate = total+coin
            dest = candidate % modulus
            if distances[dest] is None or candidate < distances[dest]:
                distances[dest] = candidate
                heappush(queue,(candidate,dest))
    return max(distances)-modulus

# Coefficients after writing the OEIS denominator as (1-x)(1-x^6)^4,
# which reverses the sign of both the printed numerator and denominator.
expected = [41,208,4,600,390,328,884,1608,282,1680,804,496,772,
            768,144,312,102,40,32,8,2,0,0,0,-1]
if __name__ == '__main__':
    a = [0,0]+[largest_missing(n) for n in range(2,33)]
    def coefficient(n):
        return sum((-1)**j*comb(4,j)*
                   ((a[n-6*j] if n>=6*j else 0) -
                    (a[n-6*j-1] if n>6*j else 0))
                   for j in range(5))
    assert [coefficient(n) for n in range(2,27)] == expected
    assert all(coefficient(n)==0 for n in range(27,33))
    print('All 25 numerator coefficients agree. The first six recurrence checks pass.')
