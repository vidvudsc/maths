"""Local coefficient comparisons for homogeneous caterpillars with one-site gaps."""
from itertools import product
from math import comb


# A term (u,v,j,w) denotes w*y**j*(1+y)**(u*a+v), where a is the leaf count.
ONE = [(0, 0, 0, 1)]
L = [(1, 1, 0, 1)]
T = L + [(0, 0, 1, 1)]
B = [(1, 0, 0, 1), (0, 0, 1, 1)]
N = [(1, 1, 2, 1)]
J = [(1, 0, 2, 1)]


def times(first, second):
    return [(a+d, b+e, c+f, v*w) for a,b,c,v in first for d,e,f,w in second]


def factor(parameter):
    if parameter is None:
        return T, ONE
    return times(T, T) + [(a,b,c,parameter*w) for a,b,c,w in N], T


def local(parameters, mode):
    h, r = factor(parameters[0])
    if mode == "factor":
        return h, h
    if mode == "single":
        p = times(B, h) + times(J, r)
        return p, p
    g, s = factor(parameters[1])
    base = times(B, times(h, g))
    return base + times(J, times(r, g)), base + times(J, times(s, h))


def coefficients(poly, leaves, limit):
    result = [0]*(limit+1)
    for u,v,j,w in poly:
        degree = u*leaves+v
        for k in range(j, min(limit, degree+j)+1):
            result[k] += w*comb(degree, k-j)
    return result


def families():
    for mode in ("factor", "single"):
        for choices in ((None,), (0,4)):
            yield mode, [(x,) for x in choices]
    for left, right in product(((None,), (0,4)), repeat=2):
        yield "pair", list(product(left, right))


def margins(f, g, k):
    middle = f[k]*g[k]
    return middle-f[k-1]*g[k+1], middle-g[k-1]*f[k+1]


def positive_differences(values):
    while values:
        if values[0] < 0:
            return False
        values = [b-a for a,b in zip(values, values[1:])]
    return True


def certify():
    last_rank = 100
    base = 32
    assert 864*101*6**95 < 7**95
    tested = 0
    for mode, corners in families():
        polys = [local(corner, mode) for corner in corners]
        for pair in polys:
            for poly in pair:
                [(leading_u, leading_v, _, leading_weight)] = [term for term in poly if term[2] == 0]
                assert leading_weight == 1 and leading_u <= 5
                assert leading_u*base+leading_v <= 5*base+4
                assert sum(w for u,v,j,w in poly) <= 144
                for u,v,j,w in poly:
                    if w and j:
                        assert 1 <= j <= 5 and leading_u-u >= 1
                        assert (leading_u-u)*base + leading_v-v >= base
        for leaves in range(1, base):
            degree = max(u*leaves+v+j for p,q in polys for u,v,j,w in p+q)
            counts = [(coefficients(p, leaves, degree), coefficients(q, leaves, degree))
                      for p,q in polys]
            for (f,_), (_,g) in product(counts, repeat=2):
                for k in range(1, degree):
                    assert min(margins(f, g, k)) >= 0, (mode, leaves, k)
        rows = []
        for leaves in range(base, base+2*last_rank+1):
            rows.append([(coefficients(p, leaves, last_rank+1),
                          coefficients(q, leaves, last_rank+1)) for p,q in polys])
        for i,j in product(range(len(polys)), repeat=2):
            for k in range(1, last_rank+1):
                samples = [margins(row[i][0], row[j][1], k) for row in rows[:2*k+1]]
                for values in zip(*samples):
                    assert positive_differences(list(values)), (mode, corners[i], corners[j], k)
                    tested += 1
    print(f"{tested} polynomial inequalities certified in the leaf count")


def check_tree_counts():
    from bounded_gaps import coefficients

    checked = 0
    for a, h, extra in product((1, 2, 3, 5, 9, 24), range(1, 14), (0, 1)):
        leaves = [a+extra] + [a]*(h-1)
        spine = [leaves[0]]
        for value in leaves[1:]:
            spine.extend((0, value))
        counts = coefficients(spine)
        # A radix above the number of all subsets keeps the coefficient encoding exact.
        y = 1 << len(counts)
        total = 0
        for count in counts:
            total = total*y + count
        l = (1+y)**(a+1)
        t, n = l+y, y*y*l
        previous, current = 1, t
        for _ in range(h-1):
            previous, current = current, t*current + n*previous
        if extra:
            candidate = current
        elif h == 1:
            candidate = (1+y)**a + y
        else:
            smaller = (current-t*previous)//n
            candidate = ((1+y)**a+y)*previous + y*y*(1+y)**a*smaller
        assert candidate == total
        checked += 1
    print(f"{checked} determinant counts matched the independent tree recurrence")


if __name__ == "__main__":
    check_tree_counts()
    certify()
