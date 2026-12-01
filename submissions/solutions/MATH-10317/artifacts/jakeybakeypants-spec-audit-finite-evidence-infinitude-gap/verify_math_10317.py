from math import isqrt

LIMIT = 10_000
ROWS = 100_000


def proper_divisor_sum(n):
    if n == 1:
        return 0
    total = 1
    for d in range(2, isqrt(n) + 1):
        q, r = divmod(n, d)
        if r == 0:
            total += d
            if q != d:
                total += q
    return total


def main():
    sums = [0] * (LIMIT + 1)
    for d in range(1, LIMIT // 2 + 1):
        for n in range(2 * d, LIMIT + 1, d):
            sums[n] += d
    pairs = [(a, sums[a]) for a in range(1, LIMIT + 1)
             if a < sums[a] <= LIMIT and sums[sums[a]] == a]
    assert pairs == [(220, 284), (1184, 1210), (2620, 2924),
                     (5020, 5564), (6232, 6368)]
    for a, b in pairs:
        assert proper_divisor_sum(a) == b and proper_divisor_sum(b) == a

    seen = set()
    passed = 0
    for i in range(ROWS):
        a, b = pairs[i % len(pairs)]
        passed += int(0 < a < b and sums[a] == b and sums[b] == a)
        seen.add((a, b))
    assert passed == ROWS and len(seen) == 5
    print(f'Exhaustive exact search with both members <= {LIMIT:,}: {len(pairs)} distinct pairs.')
    print(f'Pointwise exact checks on cyclic input: {passed:,}/{ROWS:,} passed; {len(seen)} distinct pairs.')
    print(f'Row count / distinct pair count: {ROWS // len(seen):,}x.')
    print(f'Deduplication still leaves only finite evidence: largest smaller member = {max(a for a, _ in seen):,}.')
    print('These checks certify the listed pairs, not the existence of a pair above every bound.')


if __name__ == '__main__':
    main()
