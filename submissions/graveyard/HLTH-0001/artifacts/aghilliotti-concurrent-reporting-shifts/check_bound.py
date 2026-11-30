#!/usr/bin/env python3
"""Check the reporting-delay witness for HLTH-0001 using Python's standard library."""

from fractions import Fraction as F
import json
from math import expm1, sqrt


QUANTILES = (F(1, 20), F(1, 4), F(1, 2), F(3, 4), F(19, 20))
BASELINE = tuple(120 * p for p in (F(1, 2), F(1, 4), F(1, 8), F(1, 8)))
SURGE = tuple(270 * p for p in (F(2, 9), F(1, 9), F(1, 3), F(1, 3)))
# Move one expected report into the first lag from the last, keeping the total fixed.
NEAR_SURGE = (SURGE[0] + 1, SURGE[1], SURGE[2], SURGE[3] - 1)
ONSET = 0
DEADLINES = (0, 1)


def pinball(truth, estimate, level):
    return max(level * (truth - estimate), (1 - level) * (estimate - truth))


def minimum_two_point_wis(first, second):
    """Exact minimum WIS on an equally weighted two-point target distribution."""
    terms = []
    for level in QUANTILES:
        # Between the two targets each summed pinball loss is affine, and outside
        # them it cannot improve. Therefore a minimizing quantile is a target.
        terms.append(min((pinball(first, q, level) + pinball(second, q, level)) / 2
                         for q in (first, second)))
    return F(2, 5) * sum(terms)


def visible_rates(rates, deadline):
    return {(week, delay): rate for week in range(ONSET, deadline + 1)
            for delay, rate in enumerate(rates) if week + delay <= deadline}


def poisson_tv_upper(first, second):
    assert first.keys() == second.keys()
    squared_root_distance = sum((sqrt(first[cell]) - sqrt(second[cell])) ** 2
                                for cell in first)
    return sqrt(-expm1(-squared_root_distance))


def main():
    assert sum(BASELINE) == 120 and sum(SURGE) == sum(NEAR_SURGE) == 270
    assert all(rate > 0 for rates in (BASELINE, SURGE, NEAR_SURGE) for rate in rates)
    assert minimum_two_point_wis(F(0), F(1)) == F(11, 50)

    reports = []
    for deadline in DEADLINES:
        visible_baseline = visible_rates(BASELINE, deadline)
        visible_surge = visible_rates(SURGE, deadline)
        visible_near_surge = visible_rates(NEAR_SURGE, deadline)
        assert visible_baseline == visible_surge

        # Conditional on all visible cells, the two target means have the same
        # additive observed count. Translation of that count leaves WIS unchanged.
        remaining = tuple(sum(rates[deadline + 1:]) for rates in (BASELINE, SURGE, NEAR_SURGE))
        exact_wis_bound = minimum_two_point_wis(*remaining[:2])
        assert exact_wis_bound == 33
        near_tv_upper = poisson_tv_upper(visible_baseline, visible_near_surge)
        near_wis_bound = float(minimum_two_point_wis(remaining[0], remaining[2])) * (1 - near_tv_upper)
        assert near_wis_bound > 25

        reports.append({
            "deadline_weeks_from_onset": deadline,
            "visible_post_onset_means": {f"week_{week}_lag_{lag}": float(rate)
                                         for (week, lag), rate in visible_baseline.items()},
            "exact_match": {
                "power_at_size_at_most_5pct": 0.05,
                "lower_bound_on_worst_case_expected_wis": float(exact_wis_bound),
            },
            "one_extra_expected_first_lag_report_per_cohort": {
                "upper_bound_on_total_variation": near_tv_upper,
                "upper_bound_on_power_at_size_at_most_5pct": 0.05 + near_tv_upper,
                "lower_bound_on_worst_case_expected_wis": near_wis_bound,
            },
        })

    assert visible_rates(BASELINE, 2) != visible_rates(SURGE, 2)
    print(json.dumps({
        "benchmark": "analytic witness with positive Poisson cell means",
        "baseline_lag_means": [float(rate) for rate in BASELINE],
        "surge_lag_means": [float(rate) for rate in SURGE],
        "near_surge_lag_means": [float(rate) for rate in NEAR_SURGE],
        "deadlines": reports,
    }, indent=2))


if __name__ == "__main__":
    main()
