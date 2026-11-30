from collections import Counter
from math import comb

# Sparse polynomials over Z in t and u, keyed by exponent pairs.
ZERO = Counter()
ONE = Counter({(0, 0): 1})


def add(*polys):
    result = Counter()
    for poly in polys:
        result.update(poly)
    return Counter({term: c for term, c in result.items() if c})


def neg(poly):
    return Counter({term: -c for term, c in poly.items()})


def mul(a, b):
    result = Counter()
    for (i, j), c in a.items():
        for (k, ell), d in b.items():
            result[i + k, j + ell] += c * d
    return add(result)


def matmul(a, b):
    return tuple(tuple(add(*(mul(a[i][k], b[k][j]) for k in range(2)))
                       for j in range(2)) for i in range(2))


def specialize(matrix):
    return tuple(tuple(Counter({(0, 0): p[(0, 0)]}) if p[(0, 0)] else ZERO
                       for p in row) for row in matrix)


identity = ((ONE, ZERO), (ZERO, ONE))
base_projector = ((ONE, ZERO), (ZERO, ZERO))
seen = set()
max_degree = 0
for degree in range(1, 17):
    for coefficient in range(1, 17):
        p = Counter({(i, degree - i): coefficient * comb(degree, i)
                     for i in range(degree + 1)})
        q = Counter({(1, 0): 1, (0, 1): -1})
        one_plus_pq = add(ONE, mul(p, q))
        change = ((one_plus_pq, p), (q, ONE))
        inverse = ((ONE, neg(p)), (neg(q), one_plus_pq))
        assert matmul(change, inverse) == matmul(inverse, change) == identity
        projector = matmul(matmul(change, base_projector), inverse)
        assert matmul(projector, projector) == projector
        assert specialize(projector) == base_projector
        assert matmul(matmul(inverse, projector), change) == base_projector
        assert projector != base_projector
        seen.add(tuple(tuple(sorted(poly.items())) for row in projector for poly in row))
        max_degree = max(max_degree, max(i + j for row in projector for poly in row for i, j in poly))

assert len(seen) == 256 and max_degree == 33
print(f'Distinct nonconstant projectors with exact descent certificates: {len(seen)}/256')
print(f'Maximum total polynomial degree: {max_degree}')
print('Base rings covered: 1 (Z). Variable counts covered: 1 (n = 2). Module ranks covered: 1.')
print('Projectors constructed from a known base projector: 256/256')
print('Extension witnesses inferred for independently supplied projectors: 0')