from fractions import Fraction


def constant_at_zero(num, den):
    # Polynomial coefficients in ascending degree. The tested quotients
    # are regular at zero after cancellation, so evaluation gives the
    # Laurent constant term.
    q = next((i for i, c in enumerate(den) if c), None)
    assert q is not None
    assert not any(num[:q])
    return Fraction(num[q] if q < len(num) else 0, den[q])


def ray_constant(a, b):
    # For f(x, y) = x/(x+y), substitute (x, y) = (a*t, b*t).
    return constant_at_zero((0, a), (0, a + b))


def main():
    # Take the x constant term over Q(y): x+y has nonzero constant
    # coefficient y, so the result is 0/y. Now take the y constant term.
    x_then_y = constant_at_zero((0, 0), (0, 1))
    # Take the y constant term over Q(x): the result is x/x.
    # Now take the x constant term.
    y_then_x = constant_at_zero((0, 1), (0, 1))
    diagonal = ray_constant(1, 1)
    assert (x_then_y, y_then_x, diagonal) == (0, 1, Fraction(1, 2))
    print(f'Exact constant terms: x then y = {x_then_y}; y then x = {y_then_x}; diagonal = {diagonal}')
    print(f'Changing only the iteration order changes the result by {abs(x_then_y - y_then_x)}')
    for n in (-1000, 0, 1, 1000):
        value = ray_constant(n, 1 - n)
        assert value == n
        print(f'Ray ({n}t, {1-n}t): f is identically {value} for nonzero t')


if __name__ == '__main__':
    main()
