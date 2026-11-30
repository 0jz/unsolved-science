"""Exact algebra and finite regression tests for the accompanying stochastic proof."""
from fractions import Fraction as Q
from itertools import product
import json


def geometric_sum(ratio):
    assert 0 <= ratio < 1
    return 1 / (1 - ratio)


def algebra():
    r, scale = Q(1, 5), Q(3, 4)
    moments = [scale**power * (1-r) * geometric_sum(2**power * r) for power in (0, 1, 2)]
    assert moments == [1, 1, Q(9, 4)]
    # At every positive mark exponent, small:large posterior mass is r:1.
    cap = (r + 2) / (r + 1)
    assert cap == Q(11, 6)
    # Polynomial coefficients in increasing power order. Use q=1/k so the
    # zero coefficient is the exact limit of each scaled bound at q=0.
    scaled_workload = (Q(5, 6), Q(0), Q(-5, 6))
    lower = tuple(c / cap for c in scaled_workload)
    additive_remainder = (Q(0), Q(7, 2), Q(1, 8))
    upper = tuple(c/2 + d for c, d in zip(scaled_workload, additive_remainder))
    assert lower == (Q(5, 11), Q(0), Q(-5, 11))
    assert upper == (Q(5, 12), Q(7, 2), Q(-7, 24))
    ratio_limit = lower[0]/upper[0]
    time_gap_linear_coefficient = (lower[0] - upper[0]) / Q(2, 3)
    assert ratio_limit == Q(12, 11) and time_gap_linear_coefficient == Q(5, 88)
    # Prove a finite separation for ALL k>=200. In k rather than q, the
    # constant, linear and quadratic coefficients reverse. At k=h+200 the
    # positivity certificate is just three strictly positive coefficients.
    margin = [a - Q(23, 22)*b for a, b in zip(lower, upper)]
    a, b, c = margin
    shifted = [a*200**2 + b*200 + c, 400*a + b, a]
    assert min(shifted) > 0
    return {"moments_X_0_1_2": [str(x) for x in moments], "posterior_mean_cap": str(cap),
            "liminf_response_ratio_lower_bound": str(ratio_limit),
            "liminf_response_difference_divided_by_k_lower_bound": str(time_gap_linear_coefficient),
            "ratio_exceeds_23_over_22_for_all_k_at_least": 200,
            "positive_shifted_polynomial_coefficients_ascending": [str(x) for x in shifted]}


def check_state(jobs, k, pooled, short_pooled):
    # Work is measured in half units. Each job is (arrival serial, size, residual).
    total = sum(r for _, _, r in jobs)
    short = sum(r for _, _, r in jobs if r <= 2)
    assert pooled <= total <= pooled + 4*k
    assert short <= short_pooled + 2*k
    for size in (2, 4):
        assert sum(s == size and r < s for _, s, r in jobs) <= k
    assert 4*len(jobs) <= total + short + 8*k


def finite_traces():
    # Includes clustered arrivals, ties and threshold crossings. The sample path
    # derivation in the manuscript covers arbitrary real event times and all k.
    batches = [(), (2,), (4,), (2, 4), (4, 4, 4)]
    count = 0
    for k in (1, 2, 3):
        for choices in product(batches, repeat=5):
            jobs, serial, pooled, short_pooled = [], 0, 0, 0
            for batch in (*choices, *([()] * 8)):
                for size in batch:
                    jobs.append((serial, size, size))
                    serial += 1
                pooled += sum(batch)
                short_pooled += sum(size for size in batch if size == 2)
                check_state(jobs, k, pooled, short_pooled)
                jobs.sort(key=lambda j: (j[2], j[0]))
                jobs = [(i, size, r - (p < k)) for p, (i, size, r) in enumerate(jobs)
                        if r > (p < k)]
                pooled = max(0, pooled-k)
                short_pooled = max(0, short_pooled-k)
                check_state(jobs, k, pooled, short_pooled)
            count += 1
    return count


if __name__ == "__main__":
    print(json.dumps({"exact_algebra": algebra(), "finite_trace_count": finite_traces()},
                     indent=2, sort_keys=True))
