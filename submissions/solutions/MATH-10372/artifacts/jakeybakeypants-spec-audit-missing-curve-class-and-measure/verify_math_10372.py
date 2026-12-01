from fractions import Fraction
from math import isqrt


def primes_through(limit):
    return [n for n in range(2, limit + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def frobenius_trace(p):
    # E: y^2 = x^3 - x. Good reduction at every odd prime.
    squares = {y * y % p for y in range(1, p)}
    character_sum = 0
    for x in range(p):
        rhs = (x * x * x - x) % p
        if rhs:
            character_sum += 1 if rhs in squares else -1
    return -character_sum


def main():
    limit = 2000
    rows = [(p, frobenius_trace(p)) for p in primes_through(limit) if p != 2]
    inert = [(p, a) for p, a in rows if p % 4 == 3]
    zero_count = sum(a == 0 for _, a in rows)
    # |a/(2 sqrt(p))| <= 1/8 iff 16*a*a <= p.
    central_count = sum(16 * a * a <= p for p, a in rows)
    empirical_mass = Fraction(central_count, len(rows))
    # Density <= 2/pi on an interval of width 1/4: mass <= 1/(2*pi) < 1/6.
    assert inert and all(a == 0 for _, a in inert)
    assert all(a * a <= 4 * p for p, a in rows)
    assert empirical_mass > Fraction(1, 6)
    print(f'Odd good primes <= {limit}: {len(rows)}')
    print(f'p = 3 mod 4: {len(inert)}; with exact trace zero: {sum(a == 0 for _, a in inert)}')
    print(f'All exact trace zeros: {zero_count}; empirical mass in [-1/8, 1/8]: {central_count}/{len(rows)} = {empirical_mass}')
    print('Semicircle mass in [-1/8, 1/8]: < 1/6.')
    print('All-prime argument: f(-x) = -f(x) for f(x) = x^3 - x, so the quadratic-character terms cancel whenever p = 3 mod 4.')
    print('The prime number theorem in arithmetic progressions gives these primes relative density 1/2, so the limiting lower mass in the interval is >= 1/2.')
    print(f'Exact lower bound on the limiting discrepancy: > {Fraction(1, 2) - Fraction(1, 6)}.')


if __name__ == '__main__':
    main()
