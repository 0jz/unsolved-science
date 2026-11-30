#!/usr/bin/env python3
"""Exact finite certificates for the bounds in jakeybakeypants-delayed-idle-threshold.md. Python standard library."""

import argparse
import json
from fractions import Fraction
from math import ceil, factorial, isqrt


def erlang_b(slots, offered):
    """Erlang recurrence and the independent truncated-Poisson formula."""
    blocking = Fraction(1)
    for size in range(1, slots + 1):
        blocking = offered * blocking / (size + offered * blocking)
    weights = [offered**j / factorial(j) for j in range(slots + 1)]
    if blocking != weights[-1] / sum(weights):
        raise ArithmeticError("inconsistent Erlang blocking formulas")
    return blocking


def finite_certificate(n, load, delay, exact_erlang=False):
    if n <= 0 or not 0 < load < 1 or delay <= 0:
        raise ValueError("need a positive size, a load in (0,1), and a positive lag")
    result = {"N": n, "load": str(load), "delay": str(delay)}
    unsafe = max(Fraction(0), 1 - (1 - load) / (load * delay))
    steps = ceil(2 * delay)
    # For x in [0,1), 1-x <= exp(-x). This provides an exact rational
    # lower certificate without evaluating or rounding an exponential.
    result["waiting_probability_lower_certificate"] = str(unsafe * (1 - delay / steps)**steps)
    if load * (1 + delay) > 1:
        return result

    # ceil of the fourth root, using only integer operations
    k = 1 + isqrt(isqrt(n**3 - 1))
    if not (k - 1)**4 < n**3 <= k**4:
        raise ArithmeticError("invalid reserve size")
    c = (1 + load) / (2 * load)
    q = c * k / n
    slots = n - k
    if q >= 1 or slots == 0:
        result["construction"] = "use ordinary uniform routing at this size"
        return result

    offered = load * (n - c * k) * (1 + delay)
    if not (slots - offered >= (c - 1) * k > 0 and load * c < 1):
        raise ArithmeticError("capacity slack failed")
    tail = Fraction(n) / ((c - 1)**2 * k**2)
    bound = min(Fraction(1), tail / (1-tail)) if tail < 1 else Fraction(1)
    if exact_erlang:
        blocking = erlang_b(slots, offered)
        if blocking > bound:
            raise ArithmeticError("exact blocking exceeds analytic upper bound")
        bound = blocking
    reserve_rate = load * n * (q + (1 - q) * bound) / k
    result.update(
        reserve_size=k,
        blocking_upper=str(bound),
        reserve_rate_upper=str(reserve_rate),
        reserve_stability_certified=reserve_rate < 1,
    )
    if reserve_rate < 1:
        result["waiting_probability_upper_certificate"] = str(q + (1 - q) * bound)
    return result


def self_check():
    for slots in range(1, 18):
        for offered in (Fraction(1, 5), Fraction(2), Fraction(39, 4)):
            erlang_b(slots, offered)
    above = finite_certificate(23, Fraction(3, 4), Fraction(1))
    if above["waiting_probability_lower_certificate"] != "1/6":
        raise ArithmeticError("expected the all-N rational obstruction 1/6")
    critical = [
        finite_certificate(m**4, Fraction(1, 2), Fraction(1))
        for m in (32, 64, 128)
    ]
    upper = [Fraction(x["waiting_probability_upper_certificate"]) for x in critical]
    if not (upper[0] > upper[1] > upper[2] > 0):
        raise ArithmeticError("boundary certificates failed")
    small = finite_certificate(81, Fraction(1, 2), Fraction(1), exact_erlang=True)
    if not small["reserve_stability_certified"]:
        raise ArithmeticError("small exact critical example failed")
    below = finite_certificate(400001, Fraction(1, 3), Fraction(1))
    if not below["reserve_stability_certified"]:
        raise ArithmeticError("subcritical certificate failed")
    return {
        "above_threshold": above,
        "critical_chebyshev": critical,
        "critical_erlang_slots": 81 - small["reserve_size"],
        "subcritical": below,
        "check_scope": "exact finite inequalities; the universal theorem is proved in jakeybakeypants-delayed-idle-threshold.md",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", nargs=3, metavar=("N", "LOAD", "LAG"))
    parser.add_argument("--exact-erlang", action="store_true", help="cross-check finite sums for modest N")
    args = parser.parse_args()
    if args.case:
        n_val, load_val, delay_val = args.case
        result = finite_certificate(int(n_val), Fraction(load_val), Fraction(delay_val), args.exact_erlang)
    else:
        result = self_check()
    print(json.dumps(result, indent=2, sort_keys=True))
