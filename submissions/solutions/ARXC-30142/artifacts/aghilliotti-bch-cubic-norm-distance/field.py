"""Exact F_2 polynomial arithmetic (bit i represents X**i)."""

from math import gcd


def rem(a, modulus):
    while a.bit_length() >= modulus.bit_length():
        a ^= modulus << (a.bit_length() - modulus.bit_length())
    return a


def poly_gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def mul(a, b, modulus):
    result = 0
    leading = 1 << (modulus.bit_length() - 1)
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & leading:
            a ^= modulus
    return result


def power(a, exponent, modulus):
    result = 1
    while exponent:
        if exponent & 1:
            result = mul(result, a, modulus)
        exponent >>= 1
        if exponent:
            a = mul(a, a, modulus)
    return result


def primes(value):
    factors = []
    factor = 2
    while factor * factor <= value:
        if value % factor == 0:
            factors.append(factor)
            while value % factor == 0:
                value //= factor
        factor += 1 if factor == 2 else 2
    if value > 1:
        factors.append(value)
    return factors


def is_irreducible(modulus):
    degree = modulus.bit_length() - 1
    targets = {degree // p for p in primes(degree)}
    v = 2
    for i in range(1, degree + 1):
        v = mul(v, v, modulus)
        if i in targets and poly_gcd(v ^ 2, modulus) != 1:
            return False
    return v == 2


def choose_field(s):
    degree = 3 * s
    modulus = (1 << degree) | 3
    while not is_irreducible(modulus):
        modulus += 2
    q = 1 << s
    n = q * q + q + 1
    for x in range(2, 1 << degree):
        beta = power(x, q - 1, modulus)
        if all(power(beta, n // p, modulus) != 1 for p in primes(n)):
            assert power(beta, n, modulus) == 1
            return modulus, beta
    raise RuntimeError('field has no generator of requested order')


def coset(seed, n):
    seen = set()
    while seed not in seen:
        seen.add(seed)
        seed = 2 * seed % n
    return seen


if __name__ == '__main__':
    import sys
    for s in map(int, sys.argv[1:]):
        f,b=choose_field(s)
        print(s, hex(f), hex(b), flush=True)
