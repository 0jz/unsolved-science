import math
from itertools import combinations

# ---- 1. Statement is a truncated Wikipedia-markup fragment ----
stmt = "what is the maximum chromatic number of biplanar graphs?{{citation"
open_b, close_b = stmt.count('{{'), stmt.count('}}')
print('[1] statement:', repr(stmt))
print('    unmatched template braces: open=%d close=%d' % (open_b, close_b))
print('    mentions known bounds 9..12? ', any(s in stmt for s in ('9', '12')))
print('    defines biplanar (same vertex set / edge-disjoint / simple)? ', 'vertex' in stmt or 'edge' in stmt)

# ---- 2. Edge-count necessary condition: biplanar => m <= 2(3n-6) = 6n-12 ----
def bip_edge_bound(n):
    return 2 * (3 * n - 6)
for n in (8, 9, 11, 12):
    m = n * (n - 1) // 2
    print('[2] K_%d: edges=%d, biplanar edge bound=%d, passes=%s' % (n, m, bip_edge_bound(n), m <= bip_edge_bound(n)))

# ---- 3. Sulanke-type lower-bound witness K11 - C5 (chi = 9), exact computation ----
n = 11
cyc = {frozenset((i, (i + 1) % 5)) for i in range(5)}
edges = [e for e in combinations(range(n), 2) if frozenset(e) not in cyc]
adj = [set() for _ in range(n)]
for a, b in edges:
    adj[a].add(b); adj[b].add(a)
print('[3] K11-C5: edges=%d, bound=%d' % (len(edges), bip_edge_bound(n)))

def colorable(k):
    col = [-1] * n
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    def rec(i, used):
        if i == n:
            return True
        v = order[i]
        for c in range(min(k, used + 1)):
            if all(col[u] != c for u in adj[v]):
                col[v] = c
                if rec(i + 1, max(used, c + 1)):
                    return True
                col[v] = -1
        return False
    return rec(0, 0)

chi = next(k for k in range(1, n + 1) if colorable(k))
print('    exact chromatic number of K11-C5 =', chi)
assert chi == 9

# ---- 4. Upper bound 12: edges <= 6n-12 forces min degree <= 11 for every n ----
ok = all((2 * bip_edge_bound(m)) // m <= 11 for m in range(12, 5001))
print('[4] avg degree < 12 for all 12<=n<=5000 (=> 11-degenerate => 12-colourable):', ok)

# ---- 5. Verifier-fit gap ----
print('[5] Known: 9 <= answer <= 12. Answer in {9,10,11,12} is still open.')
print('    A lower-bound witness (finite graph + coloring + two planar layers) is exactly checkable;')
print('    the matching upper-bound (<=9,10,11) is a universal statement over all graphs with no finite certificate.')
print('    The spec gives no submission format, no target value, and no rule for which side is being claimed,')
print('    so the verifier can accept the already-known chi>=9 witness (K11-C5) as a passing numeric verification.')
