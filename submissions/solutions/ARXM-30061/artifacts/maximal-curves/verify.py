#!/usr/bin/env python3
"""Exact witness checks for Fanali–Giulietti, Theorems 3.5 and 4.1."""

from collections import Counter
from math import gcd
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def finite_field(p, modulus):
    """Coefficients in ascending order, with the monic leading term omitted."""
    degree = len(modulus)
    elements = list(product(range(p), repeat=degree))
    one = (1,) + (0,) * (degree - 1)

    def add(a, b):
        return tuple((x + y) % p for x, y in zip(a, b))

    def neg(a):
        return tuple(-x % p for x in a)

    def mul(a, b):
        coefficients = [0] * (2 * degree - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coefficients[i + j] += x * y
        for i in range(2 * degree - 2, degree - 1, -1):
            for j, c in enumerate(modulus):
                coefficients[i - degree + j] -= coefficients[i] * c
        return tuple(c % p for c in coefficients[:degree])

    def power(a, n):
        b = one
        while n:
            if n % 2:
                b = mul(b, a)
            a = mul(a, a)
            n //= 2
        return b

    # In a finite commutative ring, every nonzero element having an
    # explicit inverse establishes that the ring is a field.
    require(all(mul(a, power(a, len(elements) - 2)) == one
                for a in elements[1:]), "field inverse test")
    return elements, one, add, neg, mul, power


def gk_count_and_basis():
    elements, _, add, neg, _, power = finite_field(3, (2, 1, 0, 0, 0, 0))
    trace = Counter(add(power(x, 3), x) for x in elements)
    seventh = Counter(power(z, 7) for z in elements)
    count = 1 + sum(trace[power(y, 4)] *
                    seventh[add(power(y, 9), neg(y))] for y in elements)
    genus = 1 + (7 * (2 * 3 - 2) + (27 + 1) * (7 - 1)) // 2
    require(genus == 99 and count == 6076 == 27**2 + 1 + 2 * genus * 27,
            "GK maximality")
    weights = {21*j + 27*k for j in range(4) for k in range(7)}
    require(len({w % 28 for w in weights}) == 28, "distinct pole residues")
    require(sorted(w + 28*i for w in weights for i in range(2)
                   if w + 28*i <= 28) == [0, 21, 27, 28], "GK basis")


def gk_jets():
    # Polynomial arithmetic in Y, Z and T, modulo 3 and T^4.
    def add(*polynomials):
        result = Counter()
        for polynomial in polynomials:
            result.update(polynomial)
        return {m: c % 3 for m, c in result.items() if c % 3}

    def neg(a):
        return {m: -c for m, c in a.items()}

    def mul(a, b):
        result = Counter()
        for (i, j, k), c in a.items():
            for (u, v, w), d in b.items():
                if k + w < 4:
                    result[i+u, j+v, k+w] += c*d
        return add(result)

    def power(a, n):
        result = {(0, 0, 0): 1}
        for _ in range(n):
            result = mul(result, a)
        return result

    def coefficient(a, n):
        return {(i, j, 0): c for (i, j, k), c in a.items() if k == n}

    y, z, t = ({m: 1} for m in [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
    dy = add(power(z, 7), neg(power(add(z, t), 7)))
    rhs = add(power(add(y, dy), 4), neg(power(y, 4)))
    dx = add(rhs, neg(power(rhs, 3)))
    require(add(power(dy, 9), neg(dy), power(z, 7),
                neg(power(add(z, t), 7))) == {}, "Y jet equation")
    require(add(dx, power(dx, 3), neg(rhs)) == {}, "X jet equation")
    require(coefficient(dx, 2) == coefficient(dy, 2) == {}, "order 2 row")
    minor = add(mul(coefficient(dx, 1), coefficient(dy, 3)),
                neg(mul(coefficient(dy, 1), coefficient(dx, 3))))
    relation = add(power(y, 9), neg(y), neg(power(z, 7)))
    require(add(minor, neg(power(z, 31)), neg(mul(power(z, 24), relation))) == {},
            "order 3 minor modulo the curve relation")


def kummer_witness():
    elements, one, add, neg, mul, power = finite_field(7, (1, 0))
    zero = elements[0]
    sixteenth = Counter(power(z, 16) for z in elements)
    split = Counter(power(z, 2) for z in elements)
    count = 2 + split[neg(one)] + sum(
        sixteenth[mul(t, power(add(t, one), 6))]
        for t in elements if t not in (zero, neg(one)))
    divisor_orders = (1, 6, -7)
    different = sum(16 - gcd(16, order) for order in divisor_orders)
    genus = 1 + (-2 * 16 + different) // 2
    require(genus == 7 and count == 148 == 49 + 1 + 14 * genus,
            "Kummer maximality")
    # Pairs (a,b) describe z^a/(t+1)^b.
    pole_orders = set()
    for a, b in [(3, 1), (1, 0), (8, 3)]:
        require(a >= 0 and 3*a >= 8*b, "regular at finite branches")
        pole_orders.add(7*a - 16*b)
    require(pole_orders == {5, 7, 8}, "small non-gaps")
    nongaps = {0}
    for n in range(1, 2 * genus):
        if any(n - pole in nongaps for pole in pole_orders):
            nongaps.add(n)
    require(len(nongaps) == genus, "non-gaps below twice the genus")
    orders = sorted(8 - n for n in nongaps if n <= 8)
    require(orders == [0, 1, 3, 8], "orders at infinity")
    require(orders[2] == 8 - (2 * 8) // 3, "case C equality")


if __name__ == "__main__":
    gk_count_and_basis()
    gk_jets()
    kummer_witness()
    print("[PASS] ARXM-30061: both maximal witnesses and all three order claims")
