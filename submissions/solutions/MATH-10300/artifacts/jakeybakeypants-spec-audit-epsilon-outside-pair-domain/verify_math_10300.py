from fractions import Fraction


def in_standard_domain(kappa, lam):
    half = Fraction(1, 2)
    return 0 <= kappa <= half <= lam <= 1


def main():
    half = Fraction(1, 2)
    endpoint = (half, half + half)
    assert in_standard_domain(*endpoint)
    epsilon = Fraction(3, 4)
    kappa, lam = epsilon, half + epsilon
    assert epsilon > 0
    assert not in_standard_domain(kappa, lam)
    assert kappa - half == lam - 1 == Fraction(1, 4)
    print('Domain calculation: for epsilon > 0, (epsilon, 1/2 + epsilon) lies in the standard rectangle iff epsilon <= 1/2.')
    print(f'Exact witness: epsilon={epsilon}, pair=({kappa}, {lam}).')
    print(f'Upper-bound violations: kappa - 1/2 = {kappa - half}; lambda - 1 = {lam - 1}.')
    print('The literal universal statement is false under the bounded definition, without testing any exponential-sum estimate.')


if __name__ == '__main__':
    main()
