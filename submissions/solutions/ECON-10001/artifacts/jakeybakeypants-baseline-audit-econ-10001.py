#!/usr/bin/env python3
"""Verify dated-labor reswitching on an exact rational lower envelope."""

import itertools
import json
import math
import random
from fractions import Fraction
from pathlib import Path


RESULTS = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10001.json")
SEED = 10001
FREQUENCY_PER_CLASS = 32
LOW = Fraction(0)
HIGH = Fraction(3, 2)
QUARTER_GRID = tuple(Fraction(i, 4) for i in range(7))
SAMUELSON = {"A": (0, 7, 0), "B": (6, 0, 2)}


def cost(labor, rate):
    compound = 1 + rate
    return sum(quantity * compound**lag for lag, quantity in enumerate(labor, 1))


def optimal(techniques, rate):
    costs = {name: cost(labor, rate) for name, labor in techniques.items()}
    minimum = min(costs.values())
    return tuple(sorted(name for name, value in costs.items() if value == minimum))


def rational_sqrt(value):
    num, den = math.isqrt(value.numerator), math.isqrt(value.denominator)
    if num**2 != value.numerator or den**2 != value.denominator:
        raise ValueError("Quadratic has irrational intersections, outside this rational fixture suite.")
    return Fraction(num, den)


def pair_intersections(left, right):
    # The cost difference has the common positive factor q on the test domain.
    c, b, a = [Fraction(x) - Fraction(y) for x, y in zip(left, right, strict=True)]
    if not a:
        return {-c / b - 1} if b else set()
    discriminant = b * b - 4 * a * c
    if discriminant < 0:
        return set()
    root = rational_sqrt(discriminant)
    return {(-b + sign * root) / (2 * a) - 1 for sign in (-1, 1)}


def strict_reswitching(winners):
    strict = [levels[0] for levels in winners if len(levels) == 1]
    return any(first == last and first != middle for first, middle, last in itertools.combinations(strict, 3))


def analyze(techniques):
    pairs = list(itertools.combinations(sorted(techniques), 2))
    all_pair_roots = {
        pair: {r for r in pair_intersections(*(techniques[k] for k in pair)) if LOW <= r <= HIGH}
        for pair in pairs
    }
    breakpoints = sorted({LOW, HIGH}.union(*all_pair_roots.values()))
    intervals = [
        optimal(techniques, (left + right) / 2)
        for left, right in itertools.pairwise(breakpoints)
    ]
    events = []
    for i, rate in enumerate(breakpoints):
        minimizers = optimal(techniques, rate)
        before = intervals[i - 1] if i > 0 else None
        after = intervals[i] if i < len(intervals) else None
        if before is None or after is None:
            kind = "domain_boundary"
        elif before != after:
            kind = "frontier_change"
        elif minimizers != before:
            kind = "frontier_touch"
        else:
            kind = "non_frontier_intersection"
        events.append({"rate": rate, "minimizers": minimizers, "kind": kind})

    return {
        "strict_reswitch": strict_reswitching(intervals),
        "events": events,
        "intervals": [
            {"left": left, "right": right, "minimizers": minimizers}
            for (left, right), minimizers in zip(itertools.pairwise(breakpoints), intervals, strict=True)
        ],
        "intersections_by_pair": {"-".join(pair): sorted(rates) for pair, rates in all_pair_roots.items()},
        "endpoint_grid_strict_reswitch": strict_reswitching(optimal(techniques, rate) for rate in (LOW, HIGH)),
        "quarter_grid_strict_reswitch": strict_reswitching(optimal(techniques, rate) for rate in QUARTER_GRID),
        "unrestricted_pairwise_reswitch": any(
            strict_reswitching(
                optimal({name: techniques[name] for name in pair}, (left + right) / 2)
                for left, right in itertools.pairwise(sorted({LOW, HIGH} | roots))
            )
            for pair, roots in all_pair_roots.items()
        ),
    }


def scaled_techniques(difference, base, mask=False):
    a = tuple(value + max(-delta, 0) for value, delta in zip(base, difference, strict=True))
    b = tuple(value + max(delta, 0) for value, delta in zip(base, difference, strict=True))
    return {"A": a, "B": b, "C": base} if mask else {"A": a, "B": b}


def shuffled_names(techniques, rng):
    names = list(techniques)
    rng.shuffle(names)
    return dict(zip(names, techniques.values(), strict=True))


def fixtures():
    rng = random.Random(SEED)
    for _ in range(FREQUENCY_PER_CLASS):
        # Each selected root pair lies strictly in one quarter-grid gap.
        lower_grid_index = rng.randrange(len(QUARTER_GRID) - 1) * 250
        first, second = sorted(rng.sample(range(lower_grid_index + 1, lower_grid_index + 250), 2))
        q1, q2 = 1 + Fraction(first, 1000), 1 + Fraction(second, 1000)
        base = tuple(Fraction(rng.randint(1, 100), 20) for _ in range(3))
        multiple = Fraction(rng.randint(1, 100), 20)
        difference = tuple(multiple * x for x in (q1 * q2, -(q1 + q2), 1))
        tangent = tuple(multiple * x for x in (q1 * q1, -2 * q1, 1))
        single = (-multiple * q1, multiple, 0)
        boundary = tuple(multiple * x for x in (q2, -(1 + q2), 1))
        cases = (
            ("narrow_reswitch", scaled_techniques(difference, base), True, 2),
            ("hidden_by_dominant_technique", scaled_techniques(difference, base, mask=True), False, 0),
            ("tangency", scaled_techniques(tangent, base), False, 0),
            ("one_switch", scaled_techniques(single, base), False, 1),
            ("boundary_and_one_switch", scaled_techniques(boundary, base), False, 1),
            ("strict_dominance", {"A": base, "B": tuple(value + multiple for value in base)}, False, 0),
            ("persistent_tie", {"A": base, "B": base}, False, 0),
        )
        for case_name, techniques, expected_reswitch, expected_changes in cases:
            yield case_name, shuffled_names(techniques, rng), expected_reswitch, expected_changes


def serialize(value):
    if isinstance(value, Fraction):
        return str(value)
    raise TypeError(f"Unexpected JSON value: {value!r}")


def main():
    sample_rates = (LOW, Fraction(1, 2), Fraction(3, 4), Fraction(1), HIGH)
    classic = analyze(SAMUELSON)
    data = {}
    for case_name, techniques, expected_reswitch, expected_changes in fixtures():
        evaluation = analyze(techniques)
        actual_changes = sum(event["kind"] == "frontier_change" for event in evaluation["events"])
        if evaluation["strict_reswitch"] != expected_reswitch or actual_changes != expected_changes:
            raise ValueError(f"Computed frontier disagrees with construction of {case_name}.")
        tally = data.setdefault(case_name, dict.fromkeys(
            ("cases", "exact_strict_reswitch", "exact_frontier_changes", "quarter_grid_strict_reswitch",
             "unrestricted_pairwise_reswitch", "exact_frontier_touches"), 0
        ))
        tally["cases"] += 1
        tally["exact_strict_reswitch"] += evaluation["strict_reswitch"]
        tally["exact_frontier_changes"] += actual_changes
        tally["quarter_grid_strict_reswitch"] += evaluation["quarter_grid_strict_reswitch"]
        tally["unrestricted_pairwise_reswitch"] += evaluation["unrestricted_pairwise_reswitch"]
        tally["exact_frontier_touches"] += sum(event["kind"] == "frontier_touch" for event in evaluation["events"])

    report = {
        "problem_id": "ECON-10001",
        "model": {
            "source": "Samuelson (1966), A Summing Up, DOI 10.2307/1882916, dated-labor champagne example.",
            "scope": "Published theoretical example and synthetic controls. There are no observed firms, wages, interest rates or production choices in this audit.",
            "cost_convention": "One unit of identical final output, a common positive wage normalized to one, and labor paid one to three periods before delivery. Cost at delivery sums lagged labor times (1+r)**lag. All technology sets are fixed within each run.",
            "algorithm": "For each pair, factor out the common positive q=1+r term. Solve the remaining rational degree-at-most-two difference exactly. Partition the rate interval at all pair intersections, evaluate all techniques at each rational interval midpoint and breakpoint, and search for an A–B–A pattern of unique minima in open intervals.",
            "generation": "Each seed draw chooses two off-grid rational rates within one 25-percentage-point cell and applies the parameterized difference q*(q-q1)*(q-q2), with arbitrary common dated costs and a positive multiplier. Related constructions produce ties, domination, masked crossings, or single-switch controls. Shuffle technique names in every case.",
            "rate_domain": [LOW, HIGH],
            "quarter_grid": QUARTER_GRID,
            "published_example_techniques_by_lag_1_to_3": SAMUELSON,
        },
        "published_example_costs": [
            {"rate": rate, "costs": {name: cost(labor, rate) for name, labor in SAMUELSON.items()},
             "minimum_cost_techniques": optimal(SAMUELSON, rate)}
            for rate in sample_rates
        ],
        "published_example_envelope": classic,
        "key_numbers": {
            "seed": SEED,
            "generated_cases": sum(row["cases"] for row in data.values()),
            "generated_classes": len(data),
            "classic_switch_rates": [event["rate"] for event in classic["events"] if event["kind"] == "frontier_change"],
            "classic_open_interval_minimizers": [row["minimizers"] for row in classic["intervals"]],
            "classic_endpoint_grid_reports_reswitch": classic["endpoint_grid_strict_reswitch"],
            "classic_quarter_grid_reports_reswitch": classic["quarter_grid_strict_reswitch"],
            "classic_cost_A_at_r_3_4": cost(SAMUELSON["A"], Fraction(3, 4)),
            "classic_cost_B_at_r_3_4": cost(SAMUELSON["B"], Fraction(3, 4)),
            "generated_fixture_results": data,
        },
    }
    output = json.dumps(report, indent=2, default=serialize, allow_nan=False) + "\n"
    RESULTS.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
