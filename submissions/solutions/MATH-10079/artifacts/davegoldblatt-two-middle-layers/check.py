from itertools import combinations
from math import comb


def subsets(v, size):
    return [sum(1 << i for i in items) for items in combinations(range(v), size)]


def contains_edge(edges, v):
    # Subset zeta transform with Boolean OR, starting with the edge indicators.
    has = bytearray(1 << v)
    for edge in edges:
        has[edge] = 1
    for i in range(v):
        step = 1 << i
        for block in range(step, len(has), step*2):
            for mask in range(block, block+step):
                has[mask] |= has[mask-step]
    return has


for n in range(3, 9):
    v = 2*n
    full = (1 << v)-1
    a = (1 << n)-1
    c = 1 | (((1 << (n-1))-1) << n)
    family = set(subsets(v-1, n))
    assert a | c == (1 << (v-1))-1 and (a & c).bit_count() == 1
    family.difference_update([a, c])
    family.update([full ^ a, full ^ c])
    assert len(family) == comb(v-1, n)
    assert all(any(e & (1 << i) for e in family) for i in range(v))
    assert all((full ^ e) not in family for e in family)
    has = contains_edge(family, v)
    assert all(has[s] or has[full ^ s] for s in range(full+1))
    print(f"n={n}: {len(family)} edges, full support, all {full+1} colorings covered")

pairs = [(s, 63 ^ s) for s in subsets(6, 3) if s < (63 ^ s)]
count = 0
for orientation in range(1 << len(pairs)):
    family = {pair[(orientation >> j) & 1] for j, pair in enumerate(pairs)}
    criterion = all(any((e & s) == e for e in family) for s in subsets(6, 4))
    direct = all(any((e & s) in (0, e) for e in family) for s in range(64))
    assert criterion == direct
    count += direct
print(f"n=3: {count} of 1024 labelled orientations are extremal")
