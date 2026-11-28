"""Integer checks for the two domination sequences and the composition comparison."""
from collections import Counter, defaultdict
from itertools import product


def by_subsets(n, radius, cycle):
    full = (1 << n) - 1
    balls = []
    for i in range(n):
        def distance(j):
            d = abs(i - j)
            return min(d, n - d) if cycle else d
        balls.append(sum(1 << j for j in range(n) if distance(j) <= radius))
    covered = [0] * (1 << n)
    counts = [0] * (n + 1)
    for subset in range(1 << n):
        if subset:
            bit = subset & -subset
            covered[subset] = covered[subset ^ bit] | balls[bit.bit_length() - 1]
        if covered[subset] == full:
            counts[subset.bit_count()] += 1
    return counts


def append_gap(row, cap):
    result = [0] * len(row)
    window = 0
    for i in range(1, len(row)):
        window += row[i - 1]
        if i > cap:
            window -= row[i - cap - 1]
        result[i] = window
    return result


def check_graphs(limit=120, direct_limit=14):
    graphs = direct = inequalities = 0
    for radius in range(1, limit + 1):
        unit = [1] + [0] * (limit + 1)
        cycle_row = unit
        path_row = append_gap(append_gap(unit, radius + 1), radius + 1)
        path = [[int(n == 0)] for n in range(limit + 1)]
        cycle = [[int(n == 0)] for n in range(limit + 1)]
        for k in range(1, limit + 1):
            cycle_row = append_gap(cycle_row, 2 * radius + 1)
            for n in range(k, limit + 1):
                path[n].append(path_row[n + 1])
                value, remainder = divmod(n * cycle_row[n], k)
                assert remainder == 0
                cycle[n].append(value)
            path_row = append_gap(path_row, 2 * radius + 1)
        for is_cycle, rows in ((False, path), (True, cycle)):
            for n, counts in enumerate(rows):
                graphs += 1
                if n <= direct_limit and radius <= max(1, n):
                    assert counts == by_subsets(n, radius, is_cycle), (n, radius, is_cycle)
                    direct += 1
                for k in range(1, n):
                    left = counts[k] ** 2 * k * (n - k)
                    right = counts[k - 1] * counts[k + 1] * (k + 1) * (n - k + 1)
                    assert left >= right, (n, radius, k, is_cycle)
                    inequalities += 1
    return graphs, direct, inequalities


def marked_counts(caps):
    by_total = defaultdict(Counter)
    for gaps in product(*(range(1, cap + 1) for cap in caps)):
        by_total[sum(gaps)][sum(gaps[:2])] += 1
    return by_total


def check_compositions():
    checks = 0
    for length in range(2, 5):
        for caps in product(range(1, 5), repeat=length):
            old = marked_counts(caps)
            for cap in range(1, 5):
                new = marked_counts(caps + (cap,))
                for total in old.keys() & new.keys():
                    x, y = old[total], new[total]
                    low_x = low_y = 0
                    for threshold in range(2, sum(caps[:2]) + 1):
                        low_x += x[threshold]
                        low_y += y[threshold]
                        assert low_y * x.total() >= low_x * y.total()
                        checks += 1
    return checks


if __name__ == "__main__":
    graphs, direct, ranks = check_graphs()
    print(f"{graphs} graph parameters; {direct} direct subset recounts; {ranks} rank inequalities")
    print(f"{check_compositions()} bounded-composition threshold inequalities")
