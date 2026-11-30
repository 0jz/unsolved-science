#!/usr/bin/env python3
"""Exact checks for the arbitrary-rate PSFFA formula. Python standard library only."""

from fractions import Fraction as Q
from functools import cache


def polynomial_product(left, right):
    coefficients = [Q(0)] * (len(left) + len(right) - 1)
    for i, left_coefficient in enumerate(left):
        for j, right_coefficient in enumerate(right):
            coefficients[i + j] += left_coefficient * right_coefficient
    return tuple(coefficients)


def integrate(poly):
    return (Q(0),) + tuple(value / (i + 1) for i, value in enumerate(poly))


def evaluate(poly, at):
    result = Q(0)
    for coefficient in reversed(poly):
        result = coefficient + at * result
    return result


def series(y0, end_time, mu_minus_lambda, negative_mu, majorant, order):
    """Use the terminal-letter recurrence for the ordered integrals."""
    fields = ((2, mu_minus_lambda), (3, negative_mu))

    @cache
    def coefficient(order, power):
        if order == 0:
            return (y0 ** power,)
        parts = [
            integrate(polynomial_product(rate, coefficient(order - 1, power + degree - 1)))
            for degree, rate in fields
        ]
        combined = [Q(0)] * max(map(len, parts))
        for part in parts:
            for index, entry in enumerate(part):
                combined[index] += power * entry
        return tuple(combined)

    assert 0 <= majorant < Q(1, 2)
    terms = tuple(evaluate(coefficient(n, 1), end_time) for n in range(order + 1))
    assert terms[1] == (
        y0**2 * evaluate(integrate(mu_minus_lambda), end_time)
        + y0**3 * evaluate(integrate(negative_mu), end_time)
    )

    # Check order two independently with the coefficients written out.
    first_integrals = [integrate(rate) for _, rate in fields]
    for_second_order = Q(0)
    for earlier, (earlier_degree, _) in enumerate(fields):
        for later_degree, later_rate in fields:
            ordered_integral = evaluate(
                integrate(polynomial_product(first_integrals[earlier], later_rate)),
                end_time,
            )
            for_second_order += (
                later_degree * y0 ** (earlier_degree + later_degree - 1)
                * ordered_integral
            )
    assert terms[2] == for_second_order

    total = sum(terms)
    radius = (2 * majorant) ** (order + 1)
    return total - radius, total + radius


def x_interval(y_interval):
    lower, upper = y_interval
    assert 0 < lower <= upper <= 1
    return 1 / upper - 1, 1 / lower - 1


def outward_grid(interval, digits=9):
    unit = 10 ** digits
    lower, upper = interval
    lower_grid = int(lower * unit // 1)
    upper_grid = int(-((-upper * unit) // 1))
    return f"[{lower_grid}/{unit}, {upper_grid}/{unit}]"


def main():
    end = Q(1, 16)
    x0 = Q(1, 4)
    y0 = 1 / (1 + x0)
    order = 18

    # s(t) = 1+t, lambda(t) = 1+2t, mu(t) = 2+2t.
    # Hence the exact majorant integral is (3t+t^2) on this interval.
    algebraic_mass = 3 * end + end**2
    assert algebraic_mass == Q(49, 256)
    algebraic_y = series(y0, end, (Q(1),), (Q(-2), Q(-2)), algebraic_mass, order)
    algebraic_x = x_interval(algebraic_y)

    # Independent check from the unique positive root of the cubic.
    def invariant(s, z):
        return z**3 + 3 * s * z**2 - 4 * s**3

    target = invariant(Q(1), 1 + x0)
    assert target == Q(169, 64)
    lower, upper = algebraic_x
    assert invariant(1 + end, 1 + lower) < target < invariant(1 + end, 1 + upper)

    # Inputs below have constant mu=2 and lambda=1+2t and its reversal.
    # Both are subcritical and their individual cumulative rates agree.
    rise = (Q(1), Q(-2))
    fall = (1 - 2 * end, Q(2))
    negative_mu = (Q(-2),)
    assert evaluate(integrate(rise), end) == evaluate(integrate(fall), end)
    order_mass = 3 * end - end**2
    assert order_mass == Q(47, 256)
    rising_x = x_interval(series(y0, end, rise, negative_mu, order_mass, order))
    falling_x = x_interval(series(y0, end, fall, negative_mu, order_mass, order))
    difference = (rising_x[0] - falling_x[1], rising_x[1] - falling_x[0])
    assert difference[0] > 0

    print(f"Chen–Fliess truncation order: {order}")
    print(f"Variable-ratio cubic and series agree: x(1/16) in {outward_grid(algebraic_x)}")
    print(f"Rising arrival rate: x(1/16) in {outward_grid(rising_x)}")
    print(f"Falling arrival rate: x(1/16) in {outward_grid(falling_x)}")
    print(f"Difference (rise minus fall) in {outward_grid(difference)}")


if __name__ == "__main__":
    main()
