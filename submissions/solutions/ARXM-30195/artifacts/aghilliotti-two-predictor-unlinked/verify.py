"""Exact arithmetic check for the ARXM-30195 dimension-two counterexamples."""
from collections import Counter
from fractions import Fraction
from itertools import product


def law(weights):
    outcomes = Counter(sum(weight * sign for weight, sign in zip(weights, signs))
                       for signs in product((-1, 1), repeat=len(weights)))
    return {x: Fraction(count, 2 ** len(weights)) for x, count in sorted(outcomes.items())}


def moment(distribution, order):
    return sum(probability * value ** order for value, probability in distribution.items())


def check_counterexample(a, b, r, expected_support, coefficient_squares):
    left_weights = (a, r * b, r * r * b)
    right_weights = (r * r * a, b, r * b)
    assert a == b
    left = law(left_weights)
    assert left == law(right_weights)
    assert left == {x: Fraction(1, 8) for x in expected_support}
    assert moment(law((1,)), 2) == 1
    raw_second = law((1, r))
    second_variance = moment(raw_second, 2)
    assert second_variance == 1 + r * r
    assert len(law((1,))) == 2 and len(raw_second) == 4 and len(left) == 8
    computed_squares = ((a * a, (r * b) ** 2 * second_variance),
                        ((r * r * a) ** 2, b * b * second_variance))
    assert computed_squares == coefficient_squares
    assert Counter(computed_squares[0]) != Counter(computed_squares[1])

    # Let z be the square of the second effective coefficient. Eliminate the
    # first coefficient using the variance. Fourth cumulants give a quadratic.
    variance = moment(left, 2)
    fourth_sum = -(moment(left, 4) - 3 * variance ** 2) / 2
    raw_fourth_sum = 1 + r ** 4
    lead = second_variance ** 2 + raw_fourth_sum
    expanded = (variance ** 2 - fourth_sum, -2 * variance * second_variance, lead)
    roots = (b * b, (r * b) ** 2)
    factored = (lead * roots[0] * roots[1], -lead * sum(roots), lead)
    assert expanded == factored
    assert all(variance - second_variance * root > 0 for root in roots)
    for first_squared, second_squared in computed_squares:
        assert first_squared + second_squared == variance
    return left, expanded, roots


def main():
    primary, polynomial, roots = check_counterexample(
        1, 1, Fraction(2), range(-7, 8, 2), ((1, 20), (16, 5)))
    integer, _, _ = check_counterexample(
        9, 9, Fraction(4, 3), (-37, -19, -13, -5, 5, 13, 19, 37),
        ((81, 400), (256, 225)))
    assert polynomial == (168, -210, 42) and roots == (1, 4)
    print('Primary support:', tuple(map(int, primary)), 'with mass 1/8 at each point')
    print('Exact fiber polynomial: 42 (z - 1) (z - 4)')
    print('Integer-coefficient support:', tuple(map(int, integer)), 'with mass 1/8 at each point')
    print('Checked variances, distinct squared coefficient multisets, minimality and both fibers.')


if __name__ == '__main__':
    main()
