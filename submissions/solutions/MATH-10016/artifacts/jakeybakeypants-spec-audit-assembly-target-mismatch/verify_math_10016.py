from fractions import Fraction
from math import comb


def multiply(a, b):
    # Coefficients in Q[C2], with g*g = 1.
    return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def character_values(a):
    # The two complex characters send g to +1 and -1.
    return (a[0] + a[1], a[0] - a[1])


def reduced_charpoly(n, rank):
    # Coefficients in ascending order of x^(n-rank)*(x-1)^rank mod 2.
    return (0,) * (n - rank) + tuple(comb(rank, k) % 2 for k in range(rank + 1))


def main():
    half = Fraction(1, 2)
    p_plus = (half, half)
    p_minus = (half, -half)
    assert multiply(p_plus, p_plus) == p_plus
    assert multiply(p_minus, p_minus) == p_minus
    assert multiply(p_plus, p_minus) == (0, 0)
    a, b = character_values(p_plus)
    c, d = character_values(p_minus)
    assert (a, b, c, d) == (1, 0, 0, 1)
    assert a * d - b * c == 1
    print('Complex Bost target for C2: exact idempotent rank pairs (1, 0) and (0, 1).')
    print('Their rank-pair determinant is 1; the target K0 has rank 2 since l1(C2) = C x C under the two characters.')

    # For any integral group-ring idempotent matrix, its two integer
    # evaluations are entrywise equal mod 2. Their characteristic
    # polynomials therefore agree mod 2. The exponent of x-1 in the
    # reduced polynomial is exactly the rank, in every matrix size.
    checks = 0
    for n in range(1, 33):
        signatures = [reduced_charpoly(n, r) for r in range(n + 1)]
        assert len(set(signatures)) == n + 1
        for r, signature in enumerate(signatures):
            assert signature.index(1) == n - r
            checks += 1
    assert character_values((1, 0)) == (1, 1)
    print(f'Checked {checks} reduced characteristic polynomials exactly for sizes 1 through 32.')
    print('All-size argument: the multiplicity of x is n-r, so congruent characteristic polynomials force equal ranks.')
    print('Complexification image of integral Farrell-Jones target K0: diagonal Z(1, 1), rank 1.')
    print('The Bost class (1, 0) is outside that image. This tests target substitution, not either conjecture.')


if __name__ == '__main__':
    main()
