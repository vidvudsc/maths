"""Exact counts and leaf-deletion mode comparisons for short-legged spiders."""
from functools import lru_cache


def counts(a,b,c):
    # Integer evaluation above every coefficient is an injective packing.
    n = 1+a+2*b+3*c
    x = 1 << (n+2)
    center = x*(1+x)**(a+c)*(2+x)**(b+c)
    absent = x**a*(2+x)**b*(1+3*x+x*x)**c
    excluded = (1+x)**c if not a else 0
    value = center+absent-excluded
    result = [0]*(b+c)
    for _ in range(n+1-b-c):
        value,digit = divmod(value,x)
        result.append(digit)
    assert value==0
    return result


def brute(a,b,c):
    neighborhoods = [1]
    for length,times in enumerate((a,b,c),1):
        for _ in range(times):
            prev = 0
            for _ in range(length):
                v = len(neighborhoods)
                neighborhoods[prev] |= 1 << v
                neighborhoods.append((1 << prev) | (1 << v))
                prev = v
    result = [0]*(len(neighborhoods)+1)
    for s in range(1 << len(neighborhoods)):
        if all(s & h for h in neighborhoods):
            result[s.bit_count()] += 1
    return result


def smaller(a,b,c):
    if a:
        yield a-1,b,c
    if b:
        yield a+1,b-1,c
    if c:
        yield a,b+1,c-1


def modes(row):
    peak = max(row)
    first = row.index(peak)
    last = len(row)-1-row[::-1].index(peak)
    assert all(v==peak for v in row[first:last+1])
    assert all(x<=y for x,y in zip(row[:first],row[1:first+1]))
    assert all(x>=y for x,y in zip(row[last:],row[last+1:]))
    return first,last


@lru_cache(5000)
def mode_interval(a,b,c):
    return modes(counts(a,b,c))


def main():
    graphs = comparisons = brute_cases = 0
    for total in range(26):
        for a in range(total+1):
            for b in range(total-a+1):
                c = total-a-b
                if 1+a+2*b+3*c<=15:
                    assert counts(a,b,c)==brute(a,b,c)
                    brute_cases += 1
                lo,hi = mode_interval(a,b,c)
                for small in smaller(a,b,c):
                    slo,shi = mode_interval(*small)
                    assert max(0,lo-shi,slo-hi)<=1,(a,b,c,small)
                    comparisons += 1
                graphs += 1
    print(graphs,'spiders;',comparisons,'leaf-deletion comparisons;',brute_cases,'subset enumerations')


if __name__=='__main__':
    main()
