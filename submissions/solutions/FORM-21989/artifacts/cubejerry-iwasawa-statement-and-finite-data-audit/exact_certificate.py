#!/usr/bin/env python3
"""Exact algebraic witnesses for FORM-21989; not an Iwasawa main-conjecture proof.
Run: python exact_certificate.py [--sweep]
See README.md for the universal proof and limits.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from math import comb


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def trim(coefficients: list[int]) -> list[int]:
    result = coefficients[:]
    while result and result[-1] == 0:
        result.pop()
    return result


def add(a: list[int], b: list[int]) -> list[int]:
    return trim([
        (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
        for i in range(max(len(a), len(b)))
    ])


def subtract(a: list[int], b: list[int]) -> list[int]:
    return add(a, [-v for v in b])


def evaluate(a: list[int], x: int) -> int:
    value = 0
    for coefficient in reversed(a):
        value = value * x + coefficient
    return value


def jet(a: list[int], length: int) -> list[int]:
    return [(a[i] if i < len(a) else 0) for i in range(length)]


def valuation(a: int, p: int) -> int:
    require(a != 0, "valuation is used only on nonzero integers")
    result = 0
    while a % p == 0:
        a //= p
        result += 1
    return result


def invariants(a: list[int], p: int) -> dict[str, int]:
    # mu: minimum valuation; lambda: first index attaining it.
    pairs = [(i, valuation(ai, p)) for i, ai in enumerate(a) if ai]
    require(bool(pairs), "the zero polynomial has no invariants here")
    mu = min(v for _, v in pairs)
    return {"mu": mu, "lambda": next(i for i, v in pairs if v == mu)}


def monic_remainder(a: list[int], divisor: list[int]) -> list[int]:
    divisor = trim(divisor)
    require(bool(divisor) and divisor[-1] == 1, "divisor must be monic")
    result = trim(a)
    while result and len(result) >= len(divisor):
        shift = len(result) - len(divisor)
        lead = result[-1]
        for i, coefficient in enumerate(divisor):
            result[i + shift] -= lead * coefficient
        result = trim(result)
    return result


def certify(p: int, m: int, n: int, a: int) -> dict:
    require(is_prime(p), "--prime must be prime")
    require(m >= 2, "--jet must be at least 2")
    require(n >= 0, "--layer must be nonnegative")
    require(a >= 1, "--precision must be positive")
    # Resource limit for expanded output, not for the theorem.
    require(p ** n + m <= 10000, "expanded degree exceeds 10000")

    f = [-p, 1]
    monomial = [0] * m + [1]
    g = add(f, monomial)
    order = p ** n
    omega = [0] + [comb(order, i) for i in range(1, order + 1)]
    h = add(f, [0] * m + omega)
    expected_invariants = {"mu": 0, "lambda": 1}

    require(evaluate(f, p) == 0, "f(p) must vanish")
    require(evaluate(g, p) == p ** m != 0, "g(p) must be nonzero")
    require(evaluate(h, p) == p ** m * ((1 + p) ** order - 1) != 0,
            "h(p) must be nonzero")
    require(jet(f, m) == jet(g, m) == jet(h, m), "exact jets must agree")
    require(invariants(f, p) == invariants(g, p) == invariants(h, p)
            == expected_invariants, "Iwasawa invariants must agree")
    require(monic_remainder(subtract(h, f), omega) == [],
            "h-f must vanish in Z[T]/((1+T)^(p^n)-1)")
    require(monic_remainder(g, f) == [p ** m], "division witness for g failed")
    require(monic_remainder(h, f) == [evaluate(h, p)],
            "division witness for h failed")
    modulus = p ** a
    quotient_image = [c % modulus for c in jet(f, m)]
    require(quotient_image == [c % modulus for c in jet(g, m)]
            == [c % modulus for c in jet(h, m)],
            "images in the finite quotient must agree")

    # Controls distinguish the claimed obstruction from an arbitrary pair.
    changed_low_coefficient = add(f, [1])
    unit_multiple = add(f, [0] * m + f)
    controls = {
        "changed_constant_fails_jet_equality":
            jet(f, m) != jet(changed_low_coefficient, m),
        "unit_multiple_has_zero_evaluation_and_remainder":
            evaluate(unit_multiple, p) == 0
            and monic_remainder(unit_multiple, f) == []
            and jet(unit_multiple, m) == jet(f, m),
        "constant_perturbation_fails_character_equality":
            monic_remainder([1], omega) != [],
    }
    require(all(controls.values()), "a negative control failed")

    return {
        "scope": "specification audit; no GL2 main-conjecture claim",
        "parameters": {"prime": p, "jet_length": m, "layer": n,
                       "coefficient_precision_exponent": a},
        "ring": "Z_p[[T]]; coefficient lists use ascending powers of T",
        "f": f,
        "g_finite_jet_witness": g,
        "h_finite_character_witness": h,
        "omega_layer_polynomial": omega,
        "common_exact_jet": jet(f, m),
        "common_image_mod_p_power_and_T_power": quotient_image,
        "modulus": modulus,
        "common_invariants": expected_invariants,
        "evaluation_at_T_equals_p": {"f": evaluate(f, p),
                                     "g": evaluate(g, p),
                                     "h": evaluate(h, p)},
        "h_minus_f_mod_omega": monic_remainder(subtract(h, f), omega),
        "negative_controls": controls,
        "verification": "PASS",
    }


def sweep() -> dict:
    """Reproduce a fixed collection of boundary and larger exact instances."""
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    digest = hashlib.sha256()
    count = 0
    for p in primes:
        for m in range(2, 25):
            for n in (0, 1, 2):
                result = certify(p, m, n, 5)
                digest.update(json.dumps(result, sort_keys=True,
                                         separators=(",", ":")).encode())
                digest.update(b"\n")
                count += 1
    return {
        "primes": primes,
        "jet_lengths_inclusive": [2, 24],
        "layers": [0, 1, 2],
        "coefficient_precision_exponent": 5,
        "cases_passed": count,
        "controls_per_case": 3,
        "certificate_stream_sha256": digest.hexdigest(),
        "verification": "PASS",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=3)
    parser.add_argument("--jet", type=int, default=4)
    parser.add_argument("--layer", type=int, default=2)
    parser.add_argument("--precision", type=int, default=5)
    parser.add_argument("--sweep", action="store_true",
                        help="also run the fixed 552-case exact sweep")
    args = parser.parse_args()
    report = certify(args.prime, args.jet, args.layer, args.precision)
    if args.sweep:
        report["sweep"] = sweep()
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
