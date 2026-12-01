from fractions import Fraction
from math import factorial, prod


def main():
    # Representative Fermat-type difference equation, not a claim about the paper.
    # The proposed identity is f(z)^2 + (f(z+1) - f(z))^2 = 1.
    n = 64
    points = range(n)
    roots = sorted(set(points) | {x + 1 for x in points})
    scale = factorial(n + 1)

    def genuine(z):
        return Fraction(1)

    def impostor(z):
        return 1 + Fraction(prod(z - root for root in roots), scale)

    def signature(f):
        return tuple((f(x), f(x + 1)) for x in points)

    def residual(pair):
        a, b = pair
        return a * a + (b - a) ** 2 - 1

    genuine_trace = signature(genuine)
    impostor_trace = signature(impostor)
    assert genuine_trace == impostor_trace
    passes = sum(residual(pair) == 0 for pair in impostor_trace)
    assert passes == n
    z = n + 1
    true_residual = residual((genuine(z), genuine(z + 1)))
    false_residual = residual((impostor(z), impostor(z + 1)))
    assert true_residual == 0 and false_residual == 4228
    print(f'Identical exact observations at {n} sampled shifts; impostor passes {passes}/{n}.')
    print(f'Off-grid z={z}: genuine residual={true_residual}, impostor residual={false_residual}.')
    print(f'The impostor is an entire polynomial of degree {len(roots)}, so poles cannot explain the failure.')


if __name__ == '__main__':
    main()
