import math
from itertools import permutations, combinations


def tight_cycle_edgesets(n, k):
    seen = set()
    for rest in permutations(range(1, n)):
        p = (0,) + rest
        es = frozenset(frozenset(p[(i + j) % n] for j in range(k)) for i in range(n))
        if len(es) == n:
            seen.add(es)
    return list(seen)


def decompose(n, k):
    all_edges = [frozenset(c) for c in combinations(range(n), k)]
    cycles = tight_cycle_edgesets(n, k)
    by_edge = {e: [c for c in cycles if e in c] for e in all_edges}
    sol = []

    def dfs(covered):
        if len(covered) == len(all_edges):
            return True
        e = next(x for x in all_edges if x not in covered)
        for c in by_edge[e]:
            if covered.isdisjoint(c):
                sol.append(c)
                if dfs(covered | c):
                    return True
                sol.pop()
        return False

    ok = dfs(frozenset())
    return ok, len(cycles), list(sol)


print('=== 1. Necessary divisibility: a tight Hamiltonian cycle on n vertices has n edges, so n | C(n,k) ===')
bad = []
total = 0
for k in range(2, 11):
    for n in range(k, 41):
        total += 1
        if math.comb(n, k) % n != 0:
            bad.append((n, k))
print('pairs (n,k), 2<=k<=10, k<=n<=40 tested:', total)
print('pairs violating n | C(n,k) (decomposition impossible):', len(bad), 'i.e. %.1f%%' % (100 * len(bad) / total))
print('smallest counterexamples:', sorted(bad, key=lambda t: (t[0], t[1]))[:8])

print()
print('=== 2. Exhaustive search on the literal statement (complete k-uniform hypergraph, any n) ===')
for (n, k) in [(4, 2), (6, 3), (6, 2), (5, 3), (5, 2), (7, 2)]:
    ok, ncyc, sol = decompose(n, k)
    print('K_%d^(%d): C=%d, distinct tight Ham cycles=%d, decomposition exists=%s%s' % (
        n, k, math.comb(n, k), ncyc, ok, (' (%d cycles, verified exactly)' % len(sol)) if ok else ''))

print()
print('=== 3. Consequences ===')
print('K_4^(2) (k=2, n=4) has NO tight Hamiltonian decomposition, so the statement as written')
print('(universal over all n,k, no divisibility hypothesis) is FALSE; a rigorous finite exact check refutes it.')
print('Conversely, finite instances such as K_5^(3), K_7^(2) decompose and pass an exact check,')
print('so a tier1 exact verifier cannot distinguish a finite instance from the open general conjecture.')
print('Also k=2 even n: Walecki gives Hamiltonian cycles of K_n minus a perfect matching, not K_n.')
