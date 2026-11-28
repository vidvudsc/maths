"""Exact remaining order-16 cases from the pendant-edge rank certificate."""
from functools import cache
from itertools import combinations_with_replacement, combinations


def cases(stars):
    n = 16
    m = n-sum(a+1 for a in stars)
    radix = 1 << (n+1)
    support_count = len(stars)
    types = []
    for size in range(1,m+1):
        if size >= 3:
            types.append((size,-1,-1))
        endpoints = (combinations(range(support_count),2) if size == 1 else
                     combinations_with_replacement(range(support_count),2))
        types.extend((size,a,b) for a,b in endpoints)

    @cache
    def component(t, chosen):
        size, a, b = t
        result = 0
        for bits in range(1<<size):
            dominated = bits | (bits<<1) | (bits>>1)
            if a == -1:
                dominated |= ((bits&1)<<(size-1)) | ((bits>>(size-1))&1)
            else:
                dominated |= ((chosen>>a)&1) | (((chosen>>b)&1)<<(size-1))
            if dominated & ((1<<size)-1) == (1<<size)-1:
                result += radix ** bits.bit_count()
        return result

    def walk(remaining, first, products):
        if remaining == 0:
            value = sum(products)
            row = [(value>>((n+1)*i)) % radix for i in range(n+1)]
            peak = row.index(max(row))
            assert row[:peak+1] == sorted(row[:peak+1]) and row[peak:] == sorted(row[peak:], reverse=True)
            return 1
        total = 0
        for i in range(first,len(types)):
            size = types[i][0]
            if size > remaining:
                break
            total += walk(remaining-size, i, [x*component(types[i],c) for c,x in enumerate(products)])
        return total

    products = []
    for chosen in range(1<<support_count):
        free_leaves = sum(a for i,a in enumerate(stars) if chosen>>i&1)
        forced = chosen.bit_count()+sum(stars)-free_leaves
        products.append(radix**forced * (1+radix)**free_leaves)
    return walk(m,0,products)


if __name__ == '__main__':
    print([cases(p) for p in [(1,1,2), (2,2), (2,3)]], 'path/cycle multisets all pass')
