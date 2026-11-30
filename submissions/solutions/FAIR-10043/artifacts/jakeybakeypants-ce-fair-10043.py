#!/usr/bin/env python3
"""Verify a positive-volume budget box with no competitive equilibrium."""

import argparse
from fractions import Fraction
from itertools import product
import json
from math import gcd, prod
from urllib.request import Request, urlopen

DOI = "10.1007/s10458-020-09444-z"
TITLE = "Competitive equilibrium for almost all incomes: existence and fairness"
# Graham, "Competitive equilibrium can fail near equal budgets for three
# additive agents", Table 1, in order v, w, x, y, z.
VALUATIONS = ((6, 12, 11, 9, 13), (14, 4, 1, 8, 20), (8, 6, 9, 16, 12))
# A closed box chosen for this reproducibility check. Its interior is open.
LOW = (9699, 10199, 10099)
HIGH = (9701, 10201, 10101)
GOODS = 5
AGENTS = 3
BUNDLES = tuple(product((0, 1), repeat=GOODS))


def check_source():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-CE-FAIR-10043/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)["message"]

    full_title = " ".join(work["title"] + work.get("subtitle", []))
    assert work["DOI"].casefold() == DOI
    assert full_title.casefold().replace(":", "") == TITLE.casefold().replace(":", "")
    print(f"Crossref: {work['DOI']} | {full_title}")


def bundle_value(values, bundle):
    return sum(value * included for value, included in zip(values, bundle, strict=True))


def relaxed_constraints(owners, low, high):
    """Represent the weakest price inequalities over the entire budget box."""
    rows = []
    for good in range(GOODS):
        rows.append((tuple(-int(index == good) for index in range(GOODS)), 0))
    for i, values in enumerate(VALUATIONS):
        bundle = tuple(int(owner == i) for owner in owners)
        rows.append((bundle, high[i]))
        own_value = bundle_value(values, bundle)
        for alternative in BUNDLES:
            if bundle_value(values, alternative) > own_value:
                rows.append((tuple(-coefficient for coefficient in alternative), -low[i]))
    return rows


def add_constraint(rows, coefficients, bound):
    """Keep a canonical coefficient vector and its tightest upper bound."""
    divisor = gcd(*coefficients)
    if divisor == 0:
        return bound >= 0
    key = tuple(coefficient // divisor for coefficient in coefficients)
    scaled_bound = bound / divisor
    if key not in rows or scaled_bound < rows[key]:
        rows[key] = scaled_bound
    return True


def is_feasible(constraints):
    """Exactly eliminate prices using Fourier–Motzkin elimination."""
    rows = {}
    for coefficients, bound in constraints:
        if not add_constraint(rows, coefficients, Fraction(bound)):
            return False

    for dimension in range(GOODS, 0, -1):
        if not rows:
            return True
        # Eliminate a variable with the fewest opposite-sign row pairs.
        pairs = [
            sum(key[i] > 0 for key in rows) * sum(key[i] < 0 for key in rows)
            for i in range(dimension)
        ]
        variable = pairs.index(min(pairs))
        positive = []
        negative = []
        reduced = {}
        for coefficients, bound in rows.items():
            multiplier = coefficients[variable]
            remaining = coefficients[:variable] + coefficients[variable + 1:]
            if multiplier > 0:
                positive.append((multiplier, remaining, bound))
            elif multiplier < 0:
                negative.append((-multiplier, remaining, bound))
            elif not add_constraint(reduced, remaining, bound):
                return False
        for a, upper, upper_bound in positive:
            for b, lower, lower_bound in negative:
                combined = tuple(
                    b * x + a * y for x, y in zip(upper, lower, strict=True)
                )
                if not add_constraint(reduced, combined, b * upper_bound + a * lower_bound):
                    return False
        rows = reduced
    return True


def verify_box():
    assert all(
        len({bundle_value(row, bundle) for bundle in BUNDLES}) == 2**GOODS
        for row in VALUATIONS
    )
    # Feasible control: agent 1 can buy all goods at price 2 per item.
    control = (1, 100, 1)
    assert is_feasible(relaxed_constraints((1,) * GOODS, control, control))
    excluded = sum(
        not is_feasible(relaxed_constraints(owners, LOW, HIGH))
        for owners in product(range(AGENTS), repeat=GOODS)
    )
    assert excluded == AGENTS**GOODS == 243
    volume = prod(high - low for low, high in zip(LOW, HIGH, strict=True))
    assert volume == 8
    print(f"Excluded all {excluded} allocations on box {LOW} to {HIGH}, volume {volume}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_box()


if __name__ == "__main__":
    main()
