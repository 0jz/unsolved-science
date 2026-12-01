from itertools import combinations


def triangle_free(adj):
    return all(not (adj[u] & adj[v]) for u, v in combinations(range(len(adj)), 2) if (adj[u] >> v) & 1)


def bipartite(adj):
    n = len(adj)
    universe = (1 << n) - 1
    return any(all(not (adj[u] & (side if (side >> u) & 1 else universe ^ side)) for u in range(n)) for side in range(1 << n))


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


tested = eligible = violations = 0
for n in range(5):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        adj = graph(n, (edge for i, edge in enumerate(pairs) if (mask >> i) & 1))
        tested += 1
        if triangle_free(adj):
            eligible += 1
            violations += not bipartite(adj)

cycle = graph(5, ((u, (u + 1) % 5) for u in range(5)))
assert (tested, eligible, violations) == (76, 52, 0)
assert triangle_free(cycle) and not bipartite(cycle)
print(f'Exact bounded claim verified: {tested} labeled graphs, {eligible} triangle-free, {violations} violations at orders 0 through 4.')
print('Unrestricted claim falsified exactly: the 5-cycle is triangle-free and none of its 32 two-color assignments is proper.')
print('Specification witness only: this tests the distinction between exact arithmetic and exact coverage, not a deployed verifier or a claim from the cited column.')
