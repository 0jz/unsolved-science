"""Exact certificates for the triangle resource-sharing example. Python 3.8+."""

from fractions import Fraction as Q
from itertools import product
import json


ROUTES = ({1, 2}, {2, 3}, {3, 1})


def require(condition, description):
    if not condition:
        raise ValueError(description)


def resource_loads(rates):
    return tuple(
        sum(rate for rate, route in zip(rates, ROUTES) if node in route)
        for node in (1, 2, 3)
    )


def capacity_certificate():
    feasible = [
        rates for rates in product(range(2), repeat=3)
        if max(resource_loads(rates)) <= 1
    ]
    maximum = max(map(sum, feasible))
    require(len(feasible) == 4 and maximum == 1, "microscopic schedule bound")

    # Weighting the three node inequalities by 1/2 gives sum_i rate_i <= 3/2.
    weights = (Q(1, 2),) * 3
    column_weights = [
        sum(weights[node - 1] for node in route) for route in ROUTES
    ]
    witness = (Q(1, 2),) * 3
    require(column_weights == [1, 1, 1], "fractional upper bound")
    require(resource_loads(witness) == (1, 1, 1), "fractional witness")
    require(sum(witness) == sum(weights), "matching resource bound")
    return {
        "feasible_binary_schedules": feasible,
        "microscopic_max_rate": maximum,
        "fluid_max_rate": str(sum(witness)),
        "resource_dual_weights": [str(weight) for weight in weights],
    }


def envelope_certificate():
    # y = F(x)/t, for t > 0. Each normalized envelope is the minimum of
    # one affine function and a constant. Check every breakpoint and the
    # slope on the infinite tail. Linear interpolation covers each interval.
    physical_constant = Q(1)
    survivor_slope = Q(3)
    fluid_constant = Q(3, 2)
    points = sorted({Q(0), physical_constant / survivor_slope,
                     fluid_constant / survivor_slope})
    rows = []
    for y in points:
        physical = min(physical_constant, survivor_slope * y)
        fluid = min(fluid_constant, survivor_slope * y)
        require(fluid >= physical, "deadline envelope order")
        rows.append([str(y), str(physical), str(fluid - physical)])
    require(survivor_slope * points[-1] >= max(physical_constant, fluid_constant),
            "both envelopes constant on the unbounded tail")
    require(fluid_constant - physical_constant == Q(1, 2), "strict cutoff gap")
    return {
        "normalized_cutoffs_physical_bounds_and_gaps": rows,
        "strict_gap_per_unit_time_at_minus_one": str(fluid_constant - physical_constant),
    }


def initial_cdf(x):
    return max(Q(0), min(Q(1), x + 2))


def check_inputs():
    scales = (1, 2, 7, 32, 101)
    for n in scales:
        deadlines = set()
        for i in range(1, 4):
            for k in range(1, n + 1):
                deadline = Q(-2 * n + k - 1) + Q(i, 4)
                require(deadline < 0 and deadline not in deadlines, "negative, distinct deadlines")
                deadlines.add(deadline)
                x = deadline / n
                # Between adjacent jumps the empirical CDF is constant and
                # F is affine. Both one-sided values suffice at each jump.
                for count in (k - 1, k):
                    require(abs(initial_cdf(x) - Q(count, n)) <= Q(1, n),
                            "uniform empirical CDF bound")
            arrival_times = [12 * k + Q(i, 4) for k in range(1, n + 2)]
            require(arrival_times[0] > 0, "positive first arrival")
            require(all(b - a == 12 for a, b in zip(arrival_times, arrival_times[1:])),
                    "renewal interarrival time")
    loads = resource_loads([Q(1, 12)] * 3)
    require(loads == (Q(1, 6),) * 3, "strictly subcritical resources")
    return {"input_scales_checked": list(scales), "load_per_resource": str(loads[0])}


if __name__ == "__main__":
    report = dict(capacity_certificate(), **envelope_certificate(), **check_inputs())
    print(json.dumps(report, indent=2, sort_keys=True))
