from fractions import Fraction as Q


def paired_matrices(k):
    short = k + 1
    n = 2 * short + 1
    a = [[2 if i == j else -1 if abs(i - j) == 1 and max(i, j) != short else 0
          for j in range(n)] for i in range(n)]
    p = list(range(short, n)) + list(range(short))
    c = [[a[i][j] for j in p] for i in p]
    return a, c


def dot(x, y):
    return sum(u * v for u, v in zip(x, y))


def cg_trace(a):
    n = len(a)
    x = (Q(0),) * n
    r = (Q(1),) + (Q(0),) * (n - 1)
    p = r
    rr = dot(r, r)
    trace = [(x, r)]
    for _ in range(n):
        ap = tuple(sum(v * w for v, w in zip(row, p) if v) for row in a)
        alpha = rr / dot(p, ap)
        x = tuple(u + alpha * v for u, v in zip(x, p))
        r = tuple(u - alpha * v for u, v in zip(r, ap))
        trace.append((x, r))
        rr_new = dot(r, r)
        if rr_new == 0:
            return trace
        p = tuple(u + (rr_new / rr) * v for u, v in zip(r, p))
        rr = rr_new
    raise AssertionError('CG did not terminate')


for k in (1, 8, 16):
    a, c = paired_matrices(k)
    short, long = cg_trace(a), cg_trace(c)
    assert short[:k + 1] == long[:k + 1]
    assert len(short) - 1 == k + 1
    assert len(long) - 1 == k + 2
    ra = short[k + 1][1]
    rc = long[k + 1][1]
    qa, qc = dot(ra, ra), dot(rc, rc)
    assert qa == 0 and qc == Q(1, (k + 2) ** 2)
    print(f'n={len(a)}, identical exact iterate/residual pairs through step {k}; matrices are permutation-similar')
    print(f'step {k + 1}: squared residuals {qa} versus {qc}; exact termination steps {len(short) - 1} versus {len(long) - 1}')
