"""Rank obstructions for all isolate-free graphs using their pendant edges."""
from functools import cache
from math import comb


def profiles(n, minimum=1):
    yield ()
    for leaves in range(minimum, n):
        for suffix in profiles(n - leaves - 1, leaves):
            yield (leaves,) + suffix


@cache
def allowed(free, stars, rank):
    if rank < 0:
        return 0
    if not stars:
        return comb(free, rank)
    a, rest = stars[0], stars[1:]
    return (allowed(free, rest, rank-1)
            + sum(comb(a, k) * allowed(free, rest, rank-k) for k in range(min(a, rank)+1)))


def clause_extensions(free, stars, rank, size):
    # A remaining minimal neighborhood involves free sites and possibly supports.
    fixed_supports = max(0, size - free)
    if fixed_supports > len(stars):
        return 0
    return allowed(max(0, free-size), stars[fixed_supports:], rank-size)


def excluded(n, j, stars):
    free = n - sum(a+1 for a in stars)
    cap = [allowed(free, stars, i) for i in range(j+2)]
    ext = {(i, r): clause_extensions(free, stars, i, r)
           for i in (j-1, j, j+1) for r in range(3, i+1)}
    low = max(sum(comb(2*t-1, t) for t in range(1, j+2)),
              cap[j] - free * max((ext[j, r] for r in range(3, j+1)), default=0))
    if low > min(cap[j-1],cap[j+1]-1,cap[j]):
        return True
    extensions = n - j + 1
    for d in range(1, min(j, extensions)+1):
        penalty = free * max([0]+[(d-j+r)*ext[j, r] for r in range(max(3,j-d+1),j+1)])
        if d*(cap[j]-low) > extensions*(cap[j-1]-low)+penalty:
            return True
        leaf_cost = max(0, d-j+2)*(comb(n,j)-cap[j])
        if d*(comb(n,j)-low) > extensions*(comb(n,j-1)-low)+penalty+leaf_cost:
            return True
    return False


def remaining(n):
    result = {}
    for j in range(1,n):
        s = n-2*j+1
        if s <= 2 or n-j >= 3*n//4:
            continue
        if sum(comb(2*t-1, t) for t in range(1, j+2)) > comb(n,j-1):
            continue
        candidates = [p for p in profiles(n) if not excluded(n,j,p)]
        if candidates:
            result[j] = candidates
    return result


def surviving_sizes(n, j, stars):
    from itertools import combinations_with_replacement

    free = n - sum(a+1 for a in stars)
    cap = [allowed(free, stars, i) for i in range(j+2)]
    low_shadow = sum(comb(2*t-1,t) for t in range(1,j+2))
    extensions = n-j+1
    result = []
    # j+1 represents every unused clause or clause too large to be missed.
    for sizes in combinations_with_replacement(range(3,j+2),free):
        bounds = {r: sizes.count(r)*clause_extensions(free,stars,j,r) for r in range(3,j+1)}
        low = max(low_shadow,cap[j]-sum(bounds.values()))
        if low > min(cap[j-1],cap[j],cap[j+1]-1):
            continue
        for d in range(1,min(j,extensions)+1):
            cost = sum(max(0,d-j+r)*v for r,v in bounds.items())
            leaf_cost = max(0,d-j+2)*(comb(n,j)-cap[j])
            if d*(cap[j]-low) > extensions*(cap[j-1]-low)+cost:
                break
            if d*(comb(n,j)-low) > extensions*(comb(n,j-1)-low)+cost+leaf_cost:
                break
        else:
            result.append(sizes)
    return result


if __name__ == '__main__':
    for n in range(1, 18):
        survivors = [(j, p, sizes) for j, profiles_at_rank in remaining(n).items()
                     for p in profiles_at_rank for sizes in surviving_sizes(n,j,p)]
        expected = ([(6, p, (3,)*(16-sum(a+1 for a in p)))
                     for p in [(1,1,2), (2,2), (2,3)]] if n == 16 else [])
        assert survivors == expected, (n,survivors)
    print('Orders 1 through 17 pass the rank tests except three degree profiles at order 16.')
