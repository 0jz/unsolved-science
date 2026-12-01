from math import isqrt


def prime_table(limit):
    flags = bytearray(b'\x01') * (limit + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p:limit + 1:p] = bytes((limit - p * p) // p + 1)
    return flags


def witness(n, flags, primes):
    for q in primes:
        p = n - 2 * q
        if p < 3:
            break
        if p % 2 == 1 and flags[p]:
            return p, q
    return None


def main():
    bound = 100_001
    next_odd = bound + 2
    flags = prime_table(next_odd)
    primes = [i for i in range(2, len(flags)) if flags[i]]
    certificate = []
    for n in range(7, bound + 1, 2):
        pair = witness(n, flags, primes)
        assert pair is not None, n
        certificate.append(pair)
    coverage = set()
    for n, (p, q) in zip(range(7, bound + 1, 2), certificate, strict=True):
        assert p % 2 == 1 and flags[p] and flags[q] and p + 2 * q == n
        coverage.add(p + 2 * q)
    assert len(coverage) == 49_998 and max(coverage) == bound
    assert next_odd not in coverage
    print(f'Exact certificate checks passed: {len(coverage):,}/{len(certificate):,}')
    print(f'Largest certified odd integer: {max(coverage):,}')
    print(f'First eligible integer not certified by the submitted pairs: {next_odd:,}')
    pair = witness(next_odd, flags, primes)
    assert pair is not None
    p, q = pair
    print(f'A separate check finds {next_odd:,} = {p:,} + 2*{q}; the coverage gap is not a counterexample.')


if __name__ == '__main__':
    main()
