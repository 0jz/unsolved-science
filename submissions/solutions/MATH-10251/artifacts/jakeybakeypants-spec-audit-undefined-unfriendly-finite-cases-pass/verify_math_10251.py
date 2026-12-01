import itertools, math

# Audit of MATH-10251: 'Does every countable graph have an unfriendly partition into two parts?'
# The statement never defines 'unfriendly'. We show (1) the strict reading is false on the
# triangle K3, (2) under the standard weak reading every finite graph (finite graphs are countable)
# passes, via max-cut, so an 'exact' finite check says nothing about the open infinite case.

def counts(adj, n, part):
    res = []
    for v in range(n):
        own = sum(1 for u in range(n) if adj[v][u] and part[u] == part[v])
        oth = sum(1 for u in range(n) if adj[v][u] and part[u] != part[v])
        res.append((own, oth))
    return res

def weak_ok(adj, n, part):
    return all(o <= t for o, t in counts(adj, n, part))

def strict_ok(adj, n, part):
    # strict: every non-isolated vertex has MORE neighbours across than inside
    return all((o + t == 0) or o < t for o, t in counts(adj, n, part))

def cutsize(adj, n, part):
    return sum(1 for i in range(n) for j in range(i + 1, n) if adj[i][j] and part[i] != part[j])

total = 0
weak_fail = 0
strict_fail = 0
maxcut_not_weak = 0
first_strict_counterexample = None
for n in range(1, 6):
    pairs = list(itertools.combinations(range(n), 2))
    parts = list(itertools.product((0, 1), repeat=n))
    for mask in range(1 << len(pairs)):
        adj = [[0] * n for _ in range(n)]
        for k, (i, j) in enumerate(pairs):
            if mask >> k & 1:
                adj[i][j] = adj[j][i] = 1
        total += 1
        if not any(weak_ok(adj, n, p) for p in parts):
            weak_fail += 1
        if not any(strict_ok(adj, n, p) for p in parts):
            strict_fail += 1
            if first_strict_counterexample is None:
                first_strict_counterexample = (n, [pr for k, pr in enumerate(pairs) if mask >> k & 1])
        best = max(parts, key=lambda p: cutsize(adj, n, p))
        if not weak_ok(adj, n, best):
            maxcut_not_weak += 1

print('graphs on 1..5 vertices checked (finite => countable):', total)
print('graphs with NO weak-unfriendly 2-partition:', weak_fail)
print('graphs whose max-cut partition is not weakly unfriendly:', maxcut_not_weak)
print('graphs with NO strict-unfriendly 2-partition:', strict_fail)
print('smallest strict counterexample (n, edges):', first_strict_counterexample)

k3 = [[0,1,1],[1,0,1],[1,1,0]]
print('K3 strict-ok any partition:', any(strict_ok(k3, 3, p) for p in itertools.product((0,1), repeat=3)))
print('K3 weak-ok any partition:', any(weak_ok(k3, 3, p) for p in itertools.product((0,1), repeat=3)))

assert weak_fail == 0 and maxcut_not_weak == 0
assert strict_fail > 0
print('CONFIRMED: statement is definition-dependent (strict reading is trivially FALSE on K3);')
print('weak reading is trivially TRUE for all finite graphs, so exact finite checks cannot address the open infinite case.')
