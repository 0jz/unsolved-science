"""Exclude weight five for n=4161 via syndrome orbits of pairs and triples."""
from math import comb

n = 4161
degree = 18
polynomial = 0x40009
order = (1 << degree) - 1


def product(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> degree:
            a ^= polynomial
    return out


def make_log_tables():
    for generator in range(2, 100):
        logs = [-1] * (order + 1)
        exps = []
        a = 1
        while logs[a] == -1:
            logs[a] = len(exps)
            exps.append(a)
            a = product(a, generator)
        if len(exps) == order and a == 1:
            return logs, exps
    raise AssertionError('A multiplicative generator was not found')


def main():
    logs, exps = make_log_tables()
    index = order // n
    assert index * n == order
    one = [exps[index * i] for i in range(n)]
    cube = [one[(3 * i) % n] for i in range(n)]
    def orbit(first, third):
        # Scaling all locators by the same n-th root h multiplies the first
        # syndrome by h and the third by h^3. For first != 0 the two
        # invariants below characterize this orbit, including third == 0.
        a = logs[first]
        return (a % index, (logs[third] - 3 * a) % order if third else -1)
    pairs = {orbit(1 ^ one[i], 1 ^ cube[i]) for i in range(1, (n+1)//2)}
    cyclic_orbits = hits = 0
    for first_gap in range(1, n // 3 + 1):
        for second_gap in range(first_gap, n - 2 * first_gap + 1):
            last_gap = n - first_gap - second_gap
            if last_gap == first_gap < second_gap:
                continue
            # Lexicographically smallest cyclic rotation of three positive gaps.
            a, b = first_gap, first_gap + second_gap
            cyclic_orbits += 1
            syndrome = 1 ^ one[a] ^ one[b]
            if syndrome and orbit(syndrome, 1 ^ cube[a] ^ cube[b]) in pairs:
                hits += 1
    expected = (comb(n,3) + 2*(n//3)) // n
    assert expected == cyclic_orbits and hits == 0
    # Any five distinct positions split as a pair and a triple with equal
    # syndromes. Pair first syndromes never vanish, so this excludes all five.
    beta = 0x36df0
    small = [0,57,228,1881,1938,3078]
    assert len(set(small)) == 6 and max(small) < n
    from functools import reduce
    from operator import xor
    for root in range(1,5):
        assert reduce(xor,(exps[(logs[beta]*root*i) % order] for i in small)) == 0
    print('pair orbit signatures:',len(pairs),'triple orbits:',cyclic_orbits,'matching triple orbits:',hits,'weight-six roots verified')

if __name__ == '__main__':
    main()
