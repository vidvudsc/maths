"""Exact computations for Gao–Gu Conjecture 4.13."""


def path_count(n):
    """Full integer sum over walks that can still return to zero at step 2n."""
    counts = [1]
    for step in range(1, 2*n + 1):
        highest = min(step, 2*n - step)
        next_counts = [0] * (highest + 1)
        for h in range(step % 2, highest + 1, 2):
            if h:
                next_counts[h] += (2*h - 1)**2 * counts[h-1]
            if h + 1 < len(counts):
                next_counts[h] += counts[h+1]
        counts = next_counts
    return counts[0]


def continued_fraction(n, modulus):
    """Compute [x^n]P/Q by continuants and formal power series division."""
    height = 0
    mandatory_weight = 1
    while mandatory_weight % modulus:
        mandatory_weight *= (2*height + 1)**2
        height += 1

    # The tail at the highest allowed level contains only the empty excursion.
    numerator, denominator = [1], [1]
    for level in reversed(range(height-1)):
        weight = (2*level + 1)**2
        new_denominator = denominator + [0]*max(0, len(numerator)+1-len(denominator))
        for i, coefficient in enumerate(numerator):
            new_denominator[i+1] = (new_denominator[i+1] - weight*coefficient) % modulus
        numerator, denominator = denominator, new_denominator
    terms = []
    for index in range(n+1):
        value = numerator[index] if index < len(numerator) else 0
        for lag in range(1, min(index+1, len(denominator))):
            value -= denominator[lag]*terms[index-lag]
        terms.append(value % modulus)
    return terms[n]


def valuation(value, prime):
    if not value:
        raise ValueError("The witness needs a nonzero valuation argument.")
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


if __name__ == "__main__":
    n = 785
    modulus = 5**10
    # The six least significant digits of the specified 5-adic integer.
    alpha_mod = int("111120", 5)
    predicted = valuation(n-alpha_mod, 5) + 3
    integer = path_count(n)
    residue = continued_fraction(n, modulus)
    actual = valuation(integer, 5)
    if not (predicted == 8 and actual == 9 and integer % modulus == residue == 4*5**9):
        raise ArithmeticError("The claimed counterexample did not reproduce.")
    print(f"n = {n}, predicted valuation = {predicted}, exact valuation = {actual}")
    print(f"Both methods give L_n = {residue} modulo {modulus}.")
    for index in range(4, n):
        expected = 2 if index % 2 == 0 else 3 + valuation(index-alpha_mod, 5)
        if valuation(continued_fraction(index, modulus), 5) != expected:
            raise ArithmeticError(f"Earlier failure at {index}.")
    if continued_fraction(n + 156250, modulus) != residue:
        raise ArithmeticError("The continued fraction disagrees at the next witness.")
    print("All indices from 4 through 784 agree with the formula.")
    print("The continued fraction also confirms the residue at n = 157035.")
