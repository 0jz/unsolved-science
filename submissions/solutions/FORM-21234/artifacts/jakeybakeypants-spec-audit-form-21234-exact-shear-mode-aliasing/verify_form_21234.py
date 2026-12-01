from fractions import Fraction as Q


def stress_rate(law, k, a, b):
    relaxation, retardation = law
    velocity_rate = -k * b
    return (k * (a + retardation * velocity_rate) - b) / relaxation


def main():
    laws = ((Q(4), Q(3)), (Q(6), Q(4)))
    r = Q(-1, 2)
    a, b = Q(1), Q(1, 2)
    k = 1
    # For a shared exponential, these are the residual coefficients after
    # factoring out the common exponential and spatial basis functions.
    for law in laws:
        relaxation, retardation = law
        assert relaxation > retardation > 0
        momentum = r * a + k * b
        constitutive = (1 + relaxation * r) * b - k * (1 + retardation * r) * a
        assert momentum == constitutive == 0
        print(f'Law {law[0], law[1]}: k=1 residual coefficients = {momentum}, {constitutive}')
    print('Both laws satisfy the same full velocity and stress trace for all time at k=1.')

    k = 2
    # Use identical initial velocity and stress amplitudes under both laws.
    # Momentum gives a_prime = -k*b and a_double_prime = -k*b_prime.
    curvatures = tuple(-k * stress_rate(law, k, a, b) for law in laws)
    gap = abs(curvatures[0] - curvatures[1])
    assert curvatures == (Q(9, 4), Q(13, 6))
    assert gap == Q(1, 12)
    print(f'k=2, identical initial amplitudes: a_prime(0) = {-k * b} for both laws')
    print(f'a_double_prime(0): {curvatures[0]} versus {curvatures[1]}; exact gap = {gap}')


if __name__ == '__main__':
    main()
