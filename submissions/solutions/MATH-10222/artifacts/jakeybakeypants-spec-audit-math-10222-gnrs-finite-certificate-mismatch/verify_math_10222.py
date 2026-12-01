import math
from collections import deque


def grid(k):
    n = k * k
    adj = {i: [] for i in range(n)}
    for r in range(k):
        for c in range(k):
            v = r * k + c
            if c + 1 < k:
                adj[v].append(v + 1)
                adj[v + 1].append(v)
            if r + 1 < k:
                adj[v].append(v + k)
                adj[v + k].append(v)
    return adj


def apsp(adj):
    n = len(adj)
    D = []
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    q.append(w)
        D.append(dist)
    return D


def frechet_distortion(D):
    # Frechet embedding into l1: coordinate u of vertex x is d(x,u).
    # Exact integer arithmetic, zero approximation.
    n = len(D)
    lo = None
    hi = None
    for x in range(n):
        for y in range(x + 1, n):
            l1 = sum(abs(D[x][u] - D[y][u]) for u in range(n))
            # contraction/expansion ratio as exact fraction (num, den)
            num, den = l1, D[x][y]
            if lo is None or num * lo[1] < lo[0] * den:
                lo = (num, den)
            if hi is None or num * hi[1] > hi[0] * den:
                hi = (num, den)
    # distortion = max ratio / min ratio
    return (hi[0] * lo[1], hi[1] * lo[0])


def toy_verifier(D_const, adj):
    # What an 'exact_numeric_verifier' for 'embeds with distortion <= D' can check:
    # one finite graph, one explicit embedding, exact arithmetic.
    D = apsp(adj)
    num, den = frechet_distortion(D)
    return num <= D_const * den, num / den


print('GNRS conjecture: exists universal D(family) for ALL weighted graphs in a minor-closed family.')
print('Exact finite checker accepts trivial certificates (Frechet embedding, planar grids):')
all_ok = True
for k in range(2, 8):
    n = k * k
    ok, dist = toy_verifier(n, grid(k))
    bound = n / 2
    print(f'  grid {k}x{k}: n={n:3d} exact distortion={dist:.4f} <= n/2={bound} accepted(D=n)={ok}')
    assert ok and dist <= bound + 1e-12
    all_ok = all_ok and ok

print('Any finite instance passes with D chosen as a function of n; the verifier never')
print('sees a uniform constant, the minor-closed family, or the universal quantifier.')
print('Fixed D=10: every planar grid with n<=20 is accepted, giving zero evidence about n->infinity.')
for k in (2, 3, 4):
    ok, dist = toy_verifier(10, grid(k))
    print(f'  grid {k}x{k}: accepted(D=10)={ok}, distortion={dist:.4f}')
    assert ok
print('RESULT: exact finite verification is satisfiable trivially and cannot certify or refute GNRS. Tier/adapter mismatch confirmed.' if all_ok else 'unexpected')
