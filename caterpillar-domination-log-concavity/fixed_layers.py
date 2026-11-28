"""Sufficient central comparisons at a specified excess rank, over every caterpillar."""
from functools import cache
from itertools import combinations_with_replacement, product
import sys

import numpy as np

from binary_layers import MATRICES
from gap_rank_atoms import (
    check_newton, check_tree_patterns,
    binary_end, bridge_pair, end_gaps, flatten_normalize, middle_gaps,
)


def tensor_pair(a, b):
    return tuple(a[2*(i//2)+j//2]*b[2*(i%2)+j%2]
                 for i,j in product(range(4), repeat=2))


@cache
def steps(total):
    if total == 1:
        return {(tensor_pair(a,b), tensor_pair(b,a)) for a,b in product(MATRICES, repeat=2)}
    return middle_gaps(total)


BRIDGES = {(bridge_pair(m,n),) for m,n in combinations_with_replacement(MATRICES,2)}


def extend(row, kernel):
    result = [[0]*4 for _ in range(len(row)+len(kernel)-1)]
    for i, layer in enumerate(row):
        for j, mat in enumerate(kernel):
            for q in range(4):
                result[i+j][q] += sum(layer[p]*mat[4*p+q] for p in range(4))
    return flatten_normalize(result)


@cache
def halves(word, trailing_bridge=False):
    if len(word) == 1:
        rows = binary_end() if word[0] == 1 else end_gaps(word[0])
    else:
        before = halves(word[:-1], word[-2] >= 2 and word[-1] >= 2)
        rows = {extend(r,mat) for r,mat in product(before, steps(word[-1]))}
    if trailing_bridge:
        rows = {extend(r,mat) for r,mat in product(rows,BRIDGES)}
    return tuple(row for row in rows if row)


def row_array(rows, width):
    # Coefficients before the final scalar product use arbitrary-precision integers.
    return np.array(rows, dtype=object).reshape(len(rows), width)


def exact_dots(left, right):
    bound = int(np.abs(left).max()) * int(np.abs(right).max()) * left.shape[1]
    if bound <= (1 << 63)-1:
        left, right = left.astype(np.int64), right.astype(np.int64)
    for i in range(0, len(left), 128):
        if int((left[i:i+128] @ right.T).min()) < 0:
            raise ArithmeticError("negative central comparison")


def scaled_endpoints(rows):
    # Use outward rounding. The omitted scale factors are positive for every row.
    scale = 1 << 18
    norms = np.abs(rows).sum(axis=1)[:,None]
    norms[norms==0] = 1
    return ((scale*rows // norms).astype(np.int64),
            (-((-scale*rows) // norms)).astype(np.int64))


def assert_dots(left, right):
    count = len(left)*len(right)
    if count < 100000:
        exact_dots(left, right)
        return count
    left_low,left_high = scaled_endpoints(left)
    right_low,_ = scaled_endpoints(right)
    if np.any(left_low < 0) or (1 << 36)*left.shape[1] >= 1 << 62:
        exact_dots(left,right)
        return count

    def check(li,ri):
        # Every left vector is nonnegative. Replace the entire right cluster
        # by its coordinate minima, then bound each scalar product from below.
        rl = right_low[ri]
        lower = rl.min(axis=0)
        scores = left_low[li] @ np.maximum(lower,0) + left_high[li] @ np.minimum(lower,0)
        unresolved = li[scores < 0]
        if not len(unresolved):
            return
        if len(ri) <= 8 or len(unresolved)*len(ri) < 1024:
            exact_dots(left[unresolved], right[ri])
            return
        axis = int(np.argmax(rl.max(axis=0)-lower))
        split = len(ri)//2
        order = ri[np.argpartition(rl[:,axis],split)]
        check(unresolved,order[:split])
        check(unresolved,order[split:])

    check(np.arange(len(left)),np.arange(len(right)))
    return count

def dual(row, size, target):
    zero = (0,0,0,0)
    def get(k):
        return row[k] if 0 <= k < len(row) else zero
    return [tuple(a-b for a,b in zip(get(target-i), get(target-i-1))) for i in range(size+1)]


def compare_halves(left, right, size, target):
    width = 4*(size+1)
    return assert_dots(row_array(left,width), row_array([dual(r,size,target) for r in right],width))


def verify_word(word, target):
    # A single repeated gap follows from the scalar rank-kernel theorem.
    if len(word)==1:
        return 0
    boundary = 0
    for i,t in enumerate(word):
        if boundary+t == target:
            left_word, right_word = word[:i+1], word[i+1:][::-1]
            bridge = left_word[-1] >= 2 and right_word[-1] >= 2
            left = halves(left_word,bridge)
            right = halves(right_word)
            return compare_halves(left,right,target,target)
        if boundary+t > target:
            break
        boundary += t

    left_word, right_word = word[:i], word[i+1:][::-1]
    if not left_word:
        left = halves((t,), right_word[-1]>=2)
        return compare_halves(left,halves(right_word),t,target)
    if not right_word:
        return verify_word(word[::-1],target)
    left = halves(left_word,left_word[-1]>=2)
    right = halves(right_word,right_word[-1]>=2)
    if len(left) > len(right):
        left,right = right,left
        left_word,right_word = right_word,left_word
        # Bare gap matrices are symmetric in their two spatial endpoint statuses.
    size = sum(left_word)+t
    width = 4*(size+1)
    duals = row_array([dual(r,size,target) for r in right], width)
    count = 0
    for mat in steps(t):
        extended = [extend(l,mat) for l in left]
        rows = [l for l in extended if l]
        if rows:
            count += assert_dots(row_array(rows,width),duals)
    return count


def compositions(total):
    if total == 0:
        yield ()
    for first in range(1,total+1):
        for tail in compositions(total-first):
            yield (first,)+tail


def check_rank(s):
    total = 0
    for word in compositions(2*s):
        if word > word[::-1]:
            continue
        try:
            n = verify_word(word,s)
        except ArithmeticError as e:
            raise ArithmeticError(f"pattern {word}: {e}") from e
        total += n
        print(word,n,flush=True)
    print(f"Rank {s}: {total} central comparisons passed",flush=True)


if __name__ == "__main__":
    maximum = int(sys.argv[1])
    if maximum < 1:
        raise SystemExit("rank must be positive")
    check_newton(2*maximum)
    examples = (((1,),()), ((4,),()), ((1,2),(0,)), ((2,2),(1,)),
                ((1,3),(2,)), ((2,1),(4,)), ((1,2,1),(1,2)), ((1,1,1),(2,2)))
    checked = sum(check_tree_patterns(a,r) for a,r in examples)
    print(f"{checked} conditional central margins checked by direct subset enumeration")
    for s in range(1, maximum+1):
        check_rank(s)
