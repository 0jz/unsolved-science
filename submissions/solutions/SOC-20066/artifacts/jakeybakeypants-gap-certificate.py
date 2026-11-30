"""Exact coefficient and witness checks for Scully's constant-gap question.

Run with Python 3.8+ and, optionally, a positive integer target ratio.
The companion manuscript proves the probabilistic occupation and path bounds.
"""

import argparse
import json
from fractions import Fraction


def certificate(target):
    short_size = Fraction(1, 32)
    short_rate = Fraction(4)
    long_load = Fraction(1, 4)  # long arrival rate times long size B
    short_load = short_rate * short_size
    original_load = short_load + long_load
    shadow_load = short_load + 2 * long_load
    assert original_load == Fraction(3, 8)
    assert shadow_load == Fraction(5, 8) < 1

    # Capacity gives rho + lambda_short * rho_long * (1 - h/B) <= 1.
    suffix_fraction = 1 - (1 - original_load) / (short_rate * long_load)
    assert suffix_fraction == Fraction(3, 8) > 0
    short_wait_slope = long_load * suffix_fraction**2 / 2
    min_short_mix = short_rate / (short_rate + long_load)  # smallest at B=1
    gap_mean_slope = min_short_mix * short_wait_slope
    assert short_wait_slope == Fraction(9, 512)
    assert min_short_mix == Fraction(16, 17)
    assert gap_mean_slope == Fraction(9, 544)

    # Coefficients of 1 and B in the shadow's stationary mean workload.
    denominator = 2 * (1 - shadow_load)
    workload_constant = short_rate * short_size**2 / denominator
    workload_slope = 4 * long_load / denominator
    assert (workload_constant, workload_slope) == (Fraction(1, 192), Fraction(4, 3))

    # The tagged long adds 2B before its shadow busy period.
    long_constant = workload_constant / (1 - shadow_load)
    long_slope = (workload_slope + 2) / (1 - shadow_load)
    assert (long_constant, long_slope) == (Fraction(1, 72), Fraction(80, 9))

    short_wait = short_rate * short_size**2 / (2 * (1 - short_load))
    short_bound = 2 + short_size + short_wait
    assert short_wait == Fraction(1, 448)
    assert short_bound == Fraction(911, 448)

    # The overall comparator bound is constant + reciprocal_coefficient / B.
    constant = short_bound + long_load * long_slope / short_rate
    reciprocal_coefficient = long_load * long_constant / short_rate
    assert constant == Fraction(911, 448) + Fraction(5, 9)
    assert reciprocal_coefficient == Fraction(1, 1152) > 0
    worst_upper = constant + reciprocal_coefficient  # B >= 1
    assert worst_upper < 3

    ratio_slope = gap_mean_slope / 3
    assert ratio_slope == Fraction(3, 544) > 0
    long_size = int(target // ratio_slope) + 1
    achieved = ratio_slope * long_size
    assert achieved > target
    return {
        "comparator_uniform_upper": str(worst_upper),
        "gap_mean_slope_lower": str(gap_mean_slope),
        "original_load": str(original_load),
        "ratio_slope_lower": str(ratio_slope),
        "target_ratio": target,
        "witness_long_size": long_size,
        "witness_ratio_lower": str(achieved),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target_ratio", type=int, default=1000, nargs="?")
    args = parser.parse_args()
    if args.target_ratio < 1:
        parser.error("target_ratio must be a positive integer")
    print(json.dumps(certificate(args.target_ratio), indent=2, sort_keys=True))
