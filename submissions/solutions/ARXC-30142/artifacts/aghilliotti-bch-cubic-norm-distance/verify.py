#!/usr/bin/env python3
"""Verify sparse BCH witnesses and the cyclotomic dimensions exactly."""

from functools import reduce
import json
from operator import xor
from pathlib import Path

from field import coset, is_irreducible, power, primes


def verify(seed):
    s = seed['s']
    q = 1 << s
    n = q * q + q + 1
    modulus = int(seed['modulus'], 16)
    beta = int(seed['beta'], 16)
    support = seed['support']
    assert 0 <= beta < (1 << (3 * s))
    assert modulus.bit_length() - 1 == 3 * s and is_irreducible(modulus)
    factorization = primes(n)
    assert power(beta, n, modulus) == 1
    assert all(power(beta, n // p, modulus) != 1 for p in factorization)
    assert support == sorted(set(support)) and 0 <= support[0] <= support[-1] < n
    syndromes = [reduce(xor, (power(beta, j * e, modulus) for e in support), 0)
                 for j in range(1, 5)]
    assert syndromes == [0, 0, 0, 0]
    first, second = coset(1, n), coset(3, n)
    assert len(first) == len(second) == 3 * s and first.isdisjoint(second)
    return {'s': s, 'n': n, 'k': n - len(first | second), 'weight': len(support),
            'order_prime_factors': factorization, 'syndromes': syndromes}


def main():
    seeds = json.loads(Path(__file__).with_name('seeds.json').read_text())
    print(json.dumps([verify(seed) for seed in seeds], indent=2))


if __name__ == '__main__':
    main()
