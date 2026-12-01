from itertools import combinations


def width(n):
    return 4 * (n - 1).bit_length()


def decode(a, b, bits):
    k = bits // 4
    if k == 0 or k > 3:
        return 0
    mask = (1 << k) - 1
    return ((a >> k) >> (b & mask)) & ((b >> k) >> (a & mask)) & 1


cutoff = 6
obstruction_size = 128
graphs_checked = 0
pairs_checked = 0
for n in range(1, cutoff + 1):
    k = (n - 1).bit_length()
    bits = width(n)
    pairs = list(combinations(range(n), 2))
    for graph in range(1 << len(pairs)):
        rows = [0] * n
        for t, (i, j) in enumerate(pairs):
            if (graph >> t) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        labels = [(row << k) | i for i, row in enumerate(rows)]
        assert max(labels) < (1 << bits)
        for t, (i, j) in enumerate(pairs):
            expected = (graph >> t) & 1
            assert decode(labels[i], labels[j], bits) == expected
            assert decode(labels[j], labels[i], bits) == expected
            pairs_checked += 1
        graphs_checked += 1

# Family at cap m: every graph through order m, then only edgeless graphs.
# These families are hereditary. The decoder above works at every order
# for the cap-6 family: beyond the cap, give all vertices zero labels.
for n in range(cutoff + 1, obstruction_size + 1):
    assert decode(0, 0, width(n)) == 0

n = obstruction_size
edge_bits = n * (n - 1) // 2
assignment_bits = n * width(n)
gap = edge_bits - assignment_bits
assert gap == 4544
assert (1 << edge_bits) > (1 << assignment_bits)
print(f'Exact common prefix: {graphs_checked} labeled graphs and {pairs_checked} unordered vertex pairs checked through order {cutoff}.')
print('Both hereditary families have exactly one labeled graph per order above 128.')
print(f'At order {n}, the larger family has 2^{edge_bits} labeled graphs; any fixed {width(n)}-bit decoder realizes at most 2^{assignment_bits}.')
print(f'Exact shortfall: a factor of 2^{gap}. The common prefix cannot certify this label budget, even though every prefix check is exact.')
