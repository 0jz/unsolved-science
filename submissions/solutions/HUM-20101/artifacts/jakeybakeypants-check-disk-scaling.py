#!/usr/bin/env python3
"""Verify the Disk of Sabu scale obstruction with exact rational arithmetic."""

from fractions import Fraction as Q


def reynolds_speed(scale, viscosity_ratio):
    """U_model/U_artifact at matched Reynolds number."""
    return viscosity_ratio / scale


def joint_factor_fourth(scale, viscosity_ratio):
    """Fourth power of the best joint multiplicative similarity factor."""
    target_ratio_squared = reynolds_speed(scale, viscosity_ratio) ** 2 / scale
    return max(target_ratio_squared, 1 / target_ratio_squared)


def ordinary_tolerance_feasible(scale, viscosity_ratio, tolerance):
    """Can both ratios lie in [1 - tolerance, 1 + tolerance]?"""
    return joint_factor_fourth(scale, viscosity_ratio) <= (
        (1 + tolerance) / (1 - tolerance)
    ) ** 2


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def check_endpoint(scale, viscosity_ratio, expected_fourth):
    re_speed = reynolds_speed(scale, viscosity_ratio)
    fr_speed_squared = scale
    re_speed_squared = re_speed**2
    check(re_speed_squared > fr_speed_squared, "target speed ordering")

    # At exact Re matching, the remaining Fr ratio is strictly greater than 1.
    fr_at_exact_re_squared = re_speed_squared / fr_speed_squared
    minimum_fourth = joint_factor_fourth(scale, viscosity_ratio)
    check(fr_at_exact_re_squared == minimum_fourth == expected_fourth,
          "exact Fr mismatch and sharp error factor")

    # u_opt = sqrt(A B). Avoid representing irrational u_opt or B by
    # verifying the intersection of the two speed intervals in fourth powers.
    optimal_speed_fourth = re_speed_squared * fr_speed_squared
    re_interval_lower_fourth = re_speed**4 / minimum_fourth
    fr_interval_upper_fourth = fr_speed_squared**2 * minimum_fourth
    check(re_interval_lower_fourth == optimal_speed_fourth == fr_interval_upper_fourth,
          "the smallest intervals touch at the unique optimal speed")
    check(optimal_speed_fourth / re_speed**4 == 1 / minimum_fourth,
          "Re ratio at the optimum")
    check(optimal_speed_fourth / fr_speed_squared**2 == minimum_fourth,
          "Fr ratio at the optimum")

    for tolerance_factor in (Q(1), Q(11, 10), Q(59, 50), Q(6, 5)):
        factor_fourth = tolerance_factor**4
        lower_speed_fourth = re_speed**4 / factor_fourth
        upper_speed_fourth = fr_speed_squared**2 * factor_fourth
        check((lower_speed_fourth <= upper_speed_fourth) ==
              (factor_fourth >= minimum_fourth), "speed interval feasibility")

    print(f"  Fr ratio at matched Re squared = {fr_at_exact_re_squared}")
    print(f"  Minimum multiplicative error factor to fourth power = {minimum_fourth}")
    print(f"  Optimal speed ratio to fourth power = {optimal_speed_fourth}")


def main():
    cases = (
        (60, 2, Q(2)),
        (60, 1, Q(8)),
        (61, 2, Q(226981, 108000)),
        (61, 1, Q(226981, 27000)),
    )
    water_cst, model_diameter_cm = 1, 30
    for prototype_diameter_cm, wort_cst, expected_fourth in cases:
        scale = Q(model_diameter_cm, prototype_diameter_cm)
        viscosity_ratio = Q(water_cst, wort_cst)
        print(f"{model_diameter_cm}:{prototype_diameter_cm} cm with {wort_cst} cSt wort")
        check_endpoint(scale, viscosity_ratio, expected_fourth)

    # For fixed scale, r ranges from 1/2 to 1 and is always above the
    # simultaneous-similarity threshold. Then r^2 / scale^3 is increasing in
    # r, so checking r = 1/2 gives a bound on the entire nominal viscosity range.
    for scale in (Q(1, 2), Q(30, 61)):
        check(Q(1, 2) ** 2 > scale**3, "exact Re/Fr match impossible throughout range")
        check(Q(59, 50) ** 4 < joint_factor_fourth(scale, Q(1, 2)),
              "factor of 1.18 infeasible throughout range")

    # The familiar arithmetic +/-18% interval is a different criterion.
    check(ordinary_tolerance_feasible(Q(1, 2), Q(1, 2), Q(18, 100)),
          "ordinary +/-18% is feasible in the nominal cool case")
    check(not ordinary_tolerance_feasible(Q(1, 2), Q(1, 2), Q(17, 100)),
          "ordinary +/-17% is infeasible in the nominal cool case")

    # Positive controls: exact match at full scale and at a scale whose
    # simultaneous-similarity viscosity ratio is rational.
    for scale, viscosity_ratio in ((Q(1), Q(1)), (Q(1, 4), Q(1, 8))):
        check(reynolds_speed(scale, viscosity_ratio) ** 2 == scale, "exact match control")
        check(joint_factor_fourth(scale, viscosity_ratio) == 1, "unit error control")
    check(joint_factor_fourth(Q(1, 4), Q(1, 16)) == 4, "reversed target order control")
    print("PASS: exact bounds, interval feasibility and controls")


if __name__ == "__main__":
    main()
