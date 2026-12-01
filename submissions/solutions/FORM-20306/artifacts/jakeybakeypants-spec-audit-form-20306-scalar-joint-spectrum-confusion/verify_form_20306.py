from collections import Counter
from math import gcd


def polygon(shifted):
    if shifted:
        return [(0, 0), (3, 0), (5, 2), (5, 4), (1, 8), (0, 8)]
    return [(0, 0), (5, 0), (5, 2), (3, 6), (1, 8), (0, 8)]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def edge_signature(vertices):
    edges = [(x2 - x1, y2 - y1) for (x1, y1), (x2, y2) in zip(vertices, vertices[1:] + vertices[:1])]
    lengths = [gcd(abs(x), abs(y)) for x, y in edges]
    primitive = [(x // n, y // n) for (x, y), n in zip(edges, lengths)]
    assert all(det(a, b) == 1 for a, b in zip(primitive, primitive[1:] + primitive[:1]))
    return sorted(lengths)


def joint_lattice(k, shifted):
    points = set()
    for i in range(5 * k + 1):
        width = 8 * k - max(0, i - k) - max(0, i - 3 * k)
        lo = max(0, i - 3 * k) if shifted else 0
        points.update((i, j) for j in range(lo, lo + width + 1))
    return points


def main():
    a_edges = edge_signature(polygon(False))
    b_edges = edge_signature(polygon(True))
    assert a_edges != b_edges
    print(f'Delzant polygons have distinct lattice edge lengths: {a_edges} versus {b_edges}')
    print('For every positive integer k, the multiplicity at i/k in both scalar spectra is 8*k - max(0, i-k) - max(0, i-3*k) + 1 for 0 <= i <= 5*k.')
    for k in (1, 2, 4, 8, 16):
        a = joint_lattice(k, False)
        b = joint_lattice(k, True)
        ca = Counter(i for i, j in a)
        cb = Counter(i for i, j in b)
        assert ca == cb
        assert len(a) == len(b) == 30 * k * k + 10 * k + 1
        joint_difference = len(a ^ b)
        assert joint_difference == 2 * k * (2 * k + 1)
        print(f'k={k}: scalar multiplicity error=0 across {len(ca)} eigenvalues, total multiplicity={len(a)}, joint symmetric difference={joint_difference}')


if __name__ == '__main__':
    main()
