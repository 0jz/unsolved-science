# ARXC-30147: continuous (metric-graph) independent set via grid discretization.
# Metric graph: K4, every edge a unit-length segment. Find the max number of points with
# pairwise graph distance >= d, restricting points to the subdivision grid (edge split into
# m pieces). Exact maximum clique/independent set by branch and bound; values are LOWER
# bounds for the continuous problem, increasing along divisor chains of m.
import itertools, sys
def build(m):
    V = 4
    idx = {}
    n = 4
    adj = {}
    def add(a, b, w):
        adj.setdefault(a, {})[b] = w; adj.setdefault(b, {})[a] = w
    for (a, b) in itertools.combinations(range(4), 2):
        prev = a
        for s in range(1, m):
            add(prev, n, 1.0 / m); prev = n; n += 1
        add(prev, b, 1.0 / m)
    D = [[1e9] * n for _ in range(n)]
    for i in range(n): D[i][i] = 0.0
    for a in adj:
        for b, w in adj[a].items(): D[a][b] = w
    for k in range(n):
        Dk = D[k]
        for i in range(n):
            Di = D[i]; dik = Di[k]
            for j in range(n):
                if dik + Dk[j] < Di[j]: Di[j] = dik + Dk[j]
    return n, D
def max_set(n, D, d):
    eps = 1e-9
    ok = [[D[i][j] >= d - eps for j in range(n)] for i in range(n)]
    nb = [sum(1 << j for j in range(n) if ok[i][j] and j != i) for i in range(n)]
    best = [0]
    def rec(cand, size):
        if cand == 0:
            best[0] = max(best[0], size); return
        if size + bin(cand).count("1") <= best[0]: return
        while cand:
            if size + bin(cand).count("1") <= best[0]: return
            v = cand.bit_length() - 1
            cand &= ~(1 << v)
            rec(cand & nb[v], size + 1)
    rec((1 << n) - 1, 0)
    return best[0]
print("m, d, max grid-points with pairwise dist >= d on K4 (unit edges)")
for m in (2, 4, 6, 12):
    n, D = build(m)
    row = [max_set(n, D, d) for d in (0.5, 1.0, 1.5, 2.0)]
    print(m, n, row)
sys.stdout.flush()
