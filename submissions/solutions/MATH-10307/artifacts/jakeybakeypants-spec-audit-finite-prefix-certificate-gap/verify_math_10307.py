from math import lcm


def main():
    cutoff = 1000
    moduli = range(2, 6)
    p = [1] + [0] * cutoff
    for part in range(1, cutoff + 1):
        for n in range(part, cutoff + 1):
            p[n] += p[n - part]

    step = lcm(*moduli)
    base = p[cutoff] // step

    def q(n):
        if n <= cutoff:
            return p[n]
        return step * (base + n - cutoff)

    assert q(cutoff + 1) > p[cutoff]
    assert all(q(n) == p[n] for n in range(cutoff + 1))
    print(f'Exact agreement on {cutoff + 1} partition values, including p(0).')
    covered = 0
    for m in moduli:
        counts = [0] * m
        for n in range(1, cutoff + 1):
            counts[p[n] % m] += 1
        assert all(counts)
        assert step % m == 0
        covered += m
        print(f'Modulus {m}: exact prefix counts by residue = {counts}')
    hits = sum(q(n) % 2 == 1 for n in range(1, cutoff + 1))
    print(f'All {covered} tested modulus-residue pairs have witnesses in the prefix.')
    print(f'The comparison sequence has exactly {hits} odd terms for n >= 1: every tail term is a multiple of {step}.')
    print('Thus exact finite-prefix coverage does not certify infinite recurrence.')


if __name__ == '__main__':
    main()
