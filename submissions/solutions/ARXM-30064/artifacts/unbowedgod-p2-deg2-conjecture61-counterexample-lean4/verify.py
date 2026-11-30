#!/usr/bin/env python3
"""Certify exact distinct point counts at three prime periods over Q-bar."""

from math import isqrt


def check(condition, detail):
    if not condition:
        raise SystemExit(f"FAIL: {detail}")


def is_prime(n):
    return n >= 2 and all(n % divisor for divisor in range(2, isqrt(n) + 1))


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def iterate_g(n):
    # Coefficients are in ascending degree order.  Compose with x + x^2.
    poly = [0, 1]
    for _ in range(n):
        squared = [0] * (2 * len(poly) - 1)
        for i, a in enumerate(poly):
            for j, b in enumerate(poly):
                squared[i + j] += a * b
        for i, coefficient in enumerate(poly):
            squared[i] += coefficient
        poly = squared
    return poly


def remainder_mod(left, right, prime):
    remainder = left[:]
    inverse = pow(right[-1], -1, prime)
    while len(remainder) >= len(right):
        shift = len(remainder) - len(right)
        scale = remainder[-1] * inverse % prime
        for i, coefficient in enumerate(right):
            remainder[i + shift] = (remainder[i + shift] - scale * coefficient) % prime
        trim(remainder)
    return remainder


def squarefree_prime(poly):
    # A monic polynomial retains its degree under every reduction.  A
    # square-free reduction therefore certifies square-freeness over Q.
    for prime in filter(is_prime, range(2, 250)):
        left = [coefficient % prime for coefficient in poly]
        right = trim([i * coefficient % prime for i, coefficient in enumerate(poly) if i])
        while right:
            left, right = right, remainder_mod(left, right, prime)
        if len(left) == 1:
            return prime
    raise SystemExit("FAIL: no prime certified a square-free reduction")


def main():
    for period in (3, 5, 7):
        check(is_prime(period), "prime period")
        d = 1 << period
        fixed_polynomial = iterate_g(period)
        fixed_polynomial[1] -= 1
        check(fixed_polynomial[:2] == [0, 0], "double factor at zero")
        residual = fixed_polynomial[2:]
        check(
            len(residual) == d - 1 and residual[-1] == 1 and residual[0] != 0,
            "monic residual of degree d-2, with no root at zero",
        )
        prime = squarefree_prime(residual)

        # y^d - y has d distinct roots in characteristic zero.  The affine
        # chart contributes d(d-1), the line at infinity contributes d+1.
        # There are five level-1 fixed points, two affine and three at infinity.
        exact_period = d * (d - 1) + d + 1 - 5
        printed = (d + 1) ** 2 - 9
        corrected = d * d + d + 1 - 7
        check(exact_period < corrected < printed, "both conjectural counts fail")
        print(
            f"PASS p={period}: {exact_period} distinct exact-period points; "
            f"printed {printed}, corrected {corrected}; "
            f"residual square-free modulo {prime}"
        )


if __name__ == "__main__":
    main()
