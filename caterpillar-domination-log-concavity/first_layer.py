"""Check the first-layer proof on multidegrees counted directly from vertex subsets."""
from collections import Counter
from itertools import combinations, product


def rank_table(leaves, gaps):
    blocks = []
    edges = []
    order = 0
    for i, a in enumerate(leaves):
        site = order
        block = list(range(site, site + 1 + a))
        edges.extend((site, leaf) for leaf in block[1:])
        blocks.append((block, 1))
        order += len(block)
        if i < len(gaps):
            r = gaps[i]
            bare = list(range(order, order + r))
            edges.extend(zip([site] + bare, bare + [order + r]))
            blocks.append((bare, r // 3))
            order += r

    masks = [1 << i for i in range(order)]
    for i, j in edges:
        masks[i] |= 1 << j
        masks[j] |= 1 << i
    block_masks = [(sum(1 << i for i in block), shift) for block, shift in blocks]
    counts = Counter()
    for selected in range(1 << order):
        if all(selected & mask for mask in masks):
            degree = tuple((selected & block).bit_count() - shift for block, shift in block_masks)
            assert min(degree) >= 0
            counts[degree] += 1
    return counts


def check(counts):
    for base, weight in counts.items():
        def increment(i, j=None):
            t = list(base)
            t[i] += 1
            if j is not None:
                t[j] += 1
            return counts[tuple(t)]

        singles = [increment(i) for i in range(len(base))]
        for i, single in enumerate(singles):
            assert single**2 >= weight * increment(i, i)
        for i, j in combinations(range(len(base)), 2):
            assert 2 * singles[i] * singles[j] >= weight * increment(i, j)

    layers = Counter()
    for degree, count in counts.items():
        layers[sum(degree)] += count
    assert layers[0] and layers[1]**2 > layers[0] * layers[2]


if __name__ == "__main__":
    cases = vectors = 0
    for h in range(1, 5):
        for leaves in product((1, 2, 3), repeat=h):
            for gaps in product(range(5), repeat=h-1):
                if h + sum(leaves) + sum(gaps) > 13:
                    continue
                counts = rank_table(leaves, gaps)
                check(counts)
                cases += 1
                vectors += len(counts)
    print(f"{cases} caterpillar encodings and {vectors} occupied local rank vectors passed")
