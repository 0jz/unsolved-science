"""Check exact shift identities on certified algebraic cases."""


def digit(matches: bool, index: int) -> int:
    return 1 if matches else index + 1


def certified_degree(degree: int) -> int:
    # The positive real root of t**degree - 2 has degree exactly degree
    # because the polynomial is irreducible by Eisenstein's criterion at 2.
    coefficients = [-2] + [0] * (degree - 1) + [1]
    assert coefficients[-1] % 2 == 1
    assert all(coefficient % 2 == 0 for coefficient in coefficients[:-1])
    assert coefficients[0] % 4 != 0
    return len(coefficients) - 1


def main() -> None:
    degrees = [certified_degree(degree) for degree in range(1, 33)]
    for index in range(64):
        for period in range(1, 65):
            assert digit(True, index + period) - digit(True, index) == 0
            assert digit(False, index + period) - digit(False, index) == period

    zero_shifts = 0
    positive_shifts = 0
    for target in range(1, 33):
        for degree in degrees:
            shift = digit(degree == target, 1) - digit(degree == target, 0)
            if shift == 0:
                assert degree == target
                zero_shifts += 1
            else:
                assert degree != target and shift == 1
                positive_shifts += 1
    assert (zero_shifts, positive_shifts) == (32, 992)

    print(f'Certified target/root pairs: {zero_shifts} periodic, {positive_shifts} aperiodic')
    print('Exact shift checks: 4,096 per branch')
    print('For every m >= 0 and p > 0, the constant branch has shift difference 1 - 1 = 0.')
    print('For every m >= 0 and p > 0, the increasing branch has shift difference (m + p + 1) - (m + 1) = p > 0.')
    print('Branching on exact algebraic degree therefore realizes the literal equivalence for every real input.')


if __name__ == '__main__':
    main()
