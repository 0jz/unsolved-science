from fractions import Fraction
from math import isqrt


def squarefree_part(n):
    result = 1
    p = 2
    while p * p <= n:
        parity = 0
        while n % p == 0:
            n //= p
            parity ^= 1
        if parity:
            result *= p
        p += 1
    return result * n


def main():
    # For d = 2*m*m, sqrt(d) = m*sqrt(2) and sqrt(2) = sqrt(d)/m.
    # The squarefree part is a canonical invariant of a real quadratic field.
    radicands = {2 * m * m for m in range(1, 10_001)}
    fields = {squarefree_part(d) for d in radicands}
    assert len(radicands) == 10_000
    assert all(isqrt(d) ** 2 != d for d in radicands)
    assert fields == {2}

    # O_Q(sqrt(2)) = Z[sqrt(2)] by the quadratic integer basis formula.
    # Round each rational coordinate of a quotient to the nearest integer.
    # If the residual coordinates are u and v, then each lies in [-1/2, 1/2],
    # so the residual norm u*u - 2*v*v lies in [-1/2, 1/4].
    # This uniform bound proves norm-Euclidean division, hence unique factorization.
    radius = Fraction(1, 2)
    lo, hi = -2 * radius**2, radius**2
    norm_bound = max(abs(lo), abs(hi))
    assert norm_bound < 1
    print(f'Distinct positive nonsquare radicands: {len(radicands):,}')
    print(f'Distinct quadratic fields: {len(fields)} (squarefree radicand 2)')
    print(f'Exact uniform Euclidean norm bound: {norm_bound} < 1')
    print(f'Inflation from counting radicands instead of fields: {len(radicands) // len(fields):,}x')
    print('The proof applies to every m >= 1, so infinitely many passing radicands still give just one field.')


if __name__ == '__main__':
    main()
