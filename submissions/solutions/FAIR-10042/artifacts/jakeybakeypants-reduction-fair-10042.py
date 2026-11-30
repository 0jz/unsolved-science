#!/usr/bin/env python3
"""Compute exact supporting budget intervals for small two-agent markets."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json
from math import gcd
from urllib.request import Request, urlopen

DOI = "10.1007/s10458-020-09444-z"
TITLE_PREFIX = "competitive equilibrium for almost all incomes"


def check_source():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"User-Agent": "UnsolvedScience-Reduction-FAIR-10042/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)
    assert work["doi"].casefold() == f"https://doi.org/{DOI}"
    assert work["title"].casefold().startswith(TITLE_PREFIX)
    print(f"OpenAlex: {work['doi']} | {work['title']}")


@dataclass(frozen=True)
class Interval:
    lower: F
    upper: F
    lower_open: bool
    upper_open: bool

    def contains(self, point):
        return (
            (self.lower < point or self.lower == point and not self.lower_open)
            and (point < self.upper or self.upper == point and not self.upper_open)
        )


def add_row(rows, coefficients, bound, strict):
    """Store the strongest equivalent normalized inequality."""
    scale = gcd(*coefficients)
    if scale == 0:
        return bound > 0 or bound == 0 and not strict
    key = tuple(value // scale for value in coefficients)
    bound = F(bound) / scale
    existing_bound, existing_strict = rows.get(key, (None, False))
    if existing_bound is None or (bound, not strict) < (existing_bound, not existing_strict):
        rows[key] = (bound, strict)
    return True


def price_rows(values, owners):
    goods = len(owners)
    yield (0,) * goods + (-1,), 0, True
    yield (0,) * goods + (1,), 1, True
    for good in range(goods):
        yield tuple(-int(index == good) for index in range(goods)) + (0,), 0, False

    for i, row in enumerate(values):
        # The normalized budgets are t and 1-t respectively.
        budget_slope, budget_offset = (1, 0) if i == 0 else (-1, 1)
        own = tuple(int(owner == i) for owner in owners)
        yield own + (-budget_slope,), budget_offset, False
        own_value = sum(weight * selected for weight, selected in zip(row, own, strict=True))
        for other in product((0, 1), repeat=goods):
            other_value = sum(weight * selected for weight, selected in zip(row, other, strict=True))
            if other_value > own_value:
                yield tuple(-selected for selected in other) + (budget_slope,), -budget_offset, True


def supporting_interval(values, owners):
    rows = {}
    for coefficients, bound, strict in price_rows(values, owners):
        if not add_row(rows, coefficients, bound, strict):
            return None

    # Eliminate each price. A combination is strict if either bound is strict.
    for _ in owners:
        positive, negative, reduced = [], [], {}
        for coefficients, (bound, strict) in rows.items():
            leading, rest = coefficients[0], coefficients[1:]
            if leading > 0:
                positive.append((leading, rest, bound, strict))
            elif leading < 0:
                negative.append((-leading, rest, bound, strict))
            elif not add_row(reduced, rest, bound, strict):
                return None
        for a, upper, ub, upper_strict in positive:
            for b, lower, lb, lower_strict in negative:
                coefficients = tuple(
                    b * u + a * l for u, l in zip(upper, lower, strict=True)
                )
                if not add_row(reduced, coefficients, b * ub + a * lb, upper_strict or lower_strict):
                    return None
        rows = reduced

    neg_lower, lower_open = rows[(-1,)]
    upper, upper_open = rows[(1,)]
    interval = Interval(-neg_lower, upper, lower_open, upper_open)
    if interval.contains((interval.lower + interval.upper) / 2):
        return interval
    return None


def incomplete_cells(intervals):
    """Find uncovered positive-length cells between consecutive endpoints."""
    endpoints = sorted({F(0), F(1)} | {
        endpoint for interval in intervals for endpoint in (interval.lower, interval.upper)
    })
    return [
        (a, b)
        for a, b in zip(endpoints, endpoints[1:])
        if not any(interval.contains((a + b) / 2) for interval in intervals)
    ]


def verify_witnesses():
    one_good = ((1,), (1,))
    assert supporting_interval(one_good, (0,)) == Interval(F(1, 2), F(1), True, True)
    assert supporting_interval(one_good, (1,)) == Interval(F(0), F(1, 2), True, True)

    two_goods = ((1, 2), (1, 2))
    intervals = {
        supporting_interval(two_goods, owners)
        for owners in product((0, 1), repeat=2)
    }
    assert intervals == {
        Interval(F(0), F(1, 3), True, True),
        Interval(F(0), F(1, 2), True, True),
        Interval(F(1, 2), F(1), True, True),
        Interval(F(2, 3), F(1), True, True),
    }
    assert incomplete_cells(intervals) == []
    assert not any(interval.contains(F(1, 2)) for interval in intervals)
    print("Identical values (1,2): generic support, with equal incomes excluded.")

    fraction_gaps = [Interval(F(0), F(1, 3), True, True),
                     Interval(F(2, 3), F(1), True, True)]
    assert incomplete_cells(fraction_gaps) == [(F(1, 3), F(2, 3))]
    print("Positive-length uncovered cells are distinguished from isolated endpoints.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witnesses()


if __name__ == "__main__":
    main()
