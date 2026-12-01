import math

# Pure-stdlib repro (no numpy needed).
# FORM-20466 is a SURVEY of edge-spectral-Turan problems. The catalog entry
# names no concrete statement, parameter, or acceptance predicate, yet the
# criteria accept 'exact algebraic/numeric verification with zero approximation'.
# Demonstration: a finite exact-arithmetic check of Nosal's theorem
# (triangle-free => lambda(G)^2 <= m) satisfies the literal criteria, though
# it is a known theorem, not an open conjecture. The criteria cannot tell the two apart.

def matmul(A, B, n):
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def charpoly(A, n):
    # Faddeev-LeVerrier in exact integer arithmetic; c[j] = coeff of x^j, c[n] = 1
    c = [0] * (n + 1)
    c[n] = 1
    Mprev = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        Mk = matmul(A, Mprev, n)
        for i in range(n):
            Mk[i][i] += c[n - k + 1]
        AMk = matmul(A, Mk, n)
        tr = sum(AMk[i][i] for i in range(n))
        assert tr % k == 0
        c[n - k] = -tr // k
        Mprev = Mk
    return c

def is_psd_exact(M, n):
    # symmetric integer matrix: PSD iff (-1)^k * coeff(x^(n-k)) >= 0 for all k
    c = charpoly(M, n)
    ok = all(((-1) ** k) * c[n - k] >= 0 for k in range(1, n + 1))
    return ok, c[0]

total = 0
tri_free = 0
violations = 0
equality_cases = 0
triangle_graphs_with_big_lambda = 0
triangle_graphs_failing_bound = 0

for n in (3, 4, 5):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for mask in range(1, 1 << len(edges)):
        A = [[0] * n for _ in range(n)]
        m = 0
        for b, (i, j) in enumerate(edges):
            if mask >> b & 1:
                A[i][j] = A[j][i] = 1
                m += 1
        A2 = matmul(A, A, n)
        A3 = matmul(A2, A, n)
        tri = sum(A3[i][i] for i in range(n))
        M = [[(m if i == j else 0) - A2[i][j] for j in range(n)] for i in range(n)]
        psd, det = is_psd_exact(M, n)
        total += 1
        if tri == 0:
            tri_free += 1
            if not psd:
                violations += 1
            elif det == 0:
                equality_cases += 1  # lambda^2 == m exactly (complete bipartite)
        else:
            if not psd:
                triangle_graphs_failing_bound += 1

print('labeled graphs checked (n=3..5):', total)
print('triangle-free graphs:', tri_free)
print('exact violations of lambda^2 <= m among triangle-free:', violations)
print('exact equality cases lambda^2 == m:', equality_cases)
print('graphs with triangles and lambda^2 > m (all must have triangles):', triangle_graphs_failing_bound)
assert violations == 0 and equality_cases > 0
print('=> a finite exact computation meeting the literal criteria (zero approximation)')
print('   certifies a statement the criteria never define; Nosal is a published theorem.')

# Second defect: naive float handling of the equality case lambda = sqrt(m).
bad = [m for m in range(1, 2001) if math.sqrt(m) ** 2 > m]
print('m in 1..2000 where float sqrt(m)**2 > m (false "lambda^2 > m" in naive floats):', len(bad), 'e.g.', bad[:5])
assert len(bad) > 100
print('Criteria name no target statement, size, or exact-comparison convention.')
