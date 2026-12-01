from itertools import count
from math import factorial, isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def certify_class_number_one(p):
    if p == 2:
        # Q(zeta_2)^+ = Q.
        return 1, []
    n = (p - 1) // 2
    disc = p ** ((p - 3) // 2)
    # Floor of the totally real Minkowski bound, computed without floats.
    bound = isqrt(factorial(n) ** 2 * disc // n ** (2 * n))
    assert 1 <= bound < p, 'This certificate does not handle the ramified prime.'
    prime_ideal_norms = []
    for q in range(2, bound + 1):
        if not is_prime(q):
            continue
        # Residue degree is the order of q in (Z/pZ)^*/{±1}.
        f = next(k for k in range(1, n + 1) if pow(q, k, p) in (1, p - 1))
        norm = q ** f
        prime_ideal_norms.append((q, norm))
        assert norm > bound
    # Every ideal class has a representative of norm <= bound. With no
    # prime ideal of norm <= bound, only the unit ideal can represent it.
    return bound, prime_ideal_norms


def main():
    limit = 11
    checked = [p for p in range(2, limit + 1) if is_prime(p)]
    for p in checked:
        bound, norms = certify_class_number_one(p)
        h_plus = 1
        assert h_plus % p != 0
        print(f'p={p:2d}: floor(Minkowski bound)={bound}; prime-ideal norms above candidate rational primes={norms}; h_plus={h_plus}')
    first_unchecked = next(p for p in count(limit + 1) if is_prime(p))
    print(f'Exact nondivisibility checks passed for {len(checked)}/{len(checked)} primes <= {limit}.')
    print(f'First prime outside the certificate: {first_unchecked}. No all-primes implication was supplied.')


if __name__ == '__main__':
    main()
