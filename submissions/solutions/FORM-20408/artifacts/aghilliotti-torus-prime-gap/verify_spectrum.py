"""Exact finite-field spectral certificate for the dimension-four lattice obstruction."""
from itertools import product
from math import isqrt


def prime(n):
    return n > 1 and all(n % divisor for divisor in range(2, isqrt(n) + 1))


def main():
    period, modulus, root = 11, 199, 18
    dimension, multiplicity = 4, 3
    assert prime(period) and prime(modulus)
    assert root != 1 and pow(root, period, modulus) == 1
    assert (2 * dimension + multiplicity) % modulus == period
    contributions = [
        (pow(root, exponent, modulus) + pow(root, -exponent, modulus)) % modulus
        for exponent in range(period)
    ]
    values = [
        (multiplicity + sum(contributions[exponent] for exponent in mode)) % modulus
        for mode in product(range(period), repeat=dimension)
    ]
    assert len(values) == period**dimension and all(values)
    constant = multiplicity * pow(period, -1, modulus) % modulus
    assert constant not in (0, 1)
    print(f"{len(values)} nonzero eigenvalues over F_{modulus}; root {root} has order {period}.")
    print(f"Unique solution is the constant {constant}, which is not binary.")


if __name__ == "__main__":
    main()
