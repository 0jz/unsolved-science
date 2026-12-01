from fractions import Fraction


def periodic_prefixes(period, length):
    prefixes = set()
    for seed in range(1 << period):
        word = 0
        for i in range(length):
            bit = (seed >> (period - 1 - i % period)) & 1
            word = (word << 1) | bit
        prefixes.add(word)
    return prefixes


def main():
    cutoff = 12
    for n in range(1, cutoff + 1):
        full = set(range(1 << n))
        periodic = periodic_prefixes(cutoff, n)
        assert periodic == full
    assert periodic_prefixes(cutoff, cutoff + 1) < set(range(1 << (cutoff + 1)))
    probe = cutoff + 4
    full_count = 1 << probe
    periodic_count = len(periodic_prefixes(cutoff, probe))
    assert periodic_count == 1 << cutoff
    assert full_count == 16 * periodic_count
    assert len(periodic_prefixes(cutoff, 4 * cutoff)) == periodic_count
    print(f'Identical complete prefix languages at every tested length 1 through {cutoff}: {1 << cutoff} words at the cutoff in each system.')
    print(f'First divergence at length {cutoff + 1}. At length {probe}: {full_count} full-shift words versus {periodic_count} periodic-system words.')
    print(f'Exact finite-scale word-growth rate at the cutoff: {Fraction(cutoff, cutoff)} bit per symbol in both systems.')
    print('For arbitrary length n, the exact word counts are 2**n and 2**min(n, cutoff): any short word extends to a seed, and every long word determines its seed.')
    print('The limiting topological entropies are therefore exactly 1 and 0 bits per symbol, respectively.')


if __name__ == '__main__':
    main()
