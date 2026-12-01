def main():
    bound = 10_000
    proper_sum = [0] * (bound + 1)
    for d in range(1, bound // 2 + 1):
        for n in range(2 * d, bound + 1, d):
            proper_sum[n] += d
    hits = frozenset(n for n in range(1, bound + 1) if proper_sum[n] == n)
    assert hits == {6, 28, 496, 8128}

    # These are extensions of the finite transcript, not definitions of perfection.
    def finite_extension(n):
        return n in hits

    def infinite_extension(n):
        return n in hits or n > bound

    for n in range(1, bound + 1):
        exact = proper_sum[n] == n
        assert finite_extension(n) == exact == infinite_extension(n)
    print(f'Exact proper-divisor checks: {bound}; perfect numbers: {sorted(hits)}')
    print(f'Finite extension: exactly {len(hits)} hits, largest {max(hits)}.')
    print(f'Infinite extension: for every integer threshold T, max(T, {bound}) + 1 is a hit above T.')
    print(f'Identical results on all {bound} checked inputs; opposite answers to infinitude for the two extensions.')


if __name__ == '__main__':
    main()
