import itertools
from collections import defaultdict


def count_flows(n, edges, k):
    """Exact count of nowhere-zero Z_k-flows on a multigraph (loops/parallel edges ok).
    Oriented edge (u,v): flow value x leaves u and enters v."""
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    tree, cotree = [], []
    for i, (u, v) in enumerate(edges):
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            tree.append(i)
        else:
            cotree.append(i)
    total = 0
    for vals in itertools.product(range(1, k), repeat=len(cotree)):
        bal = [0] * n  # net outflow of already-assigned edges
        for i, x in zip(cotree, vals):
            u, v = edges[i]
            bal[u] += x
            bal[v] -= x
        deg = [0] * n
        inc = defaultdict(list)
        for i in tree:
            u, v = edges[i]
            deg[u] += 1
            deg[v] += 1
            inc[u].append(i)
            inc[v].append(i)
        removed = set()
        stack = [v for v in range(n) if deg[v] == 1]
        ok = True
        while stack and ok:
            v = stack.pop()
            if deg[v] != 1:
                continue
            e = next(i for i in inc[v] if i not in removed)
            removed.add(e)
            a, b = edges[e]
            if v == a:
                x = (-bal[v]) % k
                other = b
                bal[a] += x
                bal[b] -= x
            else:
                x = bal[v] % k
                other = a
                bal[b] -= x
                bal[a] += x
            if x == 0:
                ok = False
                break
            deg[v] -= 1
            deg[other] -= 1
            if deg[other] == 1:
                stack.append(other)
        if ok and all(b % k == 0 for b in bal):
            total += 1
    return total


def petersen():
    e = [(i, (i + 1) % 5) for i in range(5)]
    e += [(i, i + 5) for i in range(5)]
    e += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return 10, e


graphs = {
    'K4': (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
    'K33': (6, [(i, 3 + j) for i in range(3) for j in range(3)]),
    'Petersen': petersen(),
    'prism': (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
    'theta(3 parallel)': (2, [(0, 1)] * 3),
    'loop+triangle': (3, [(0, 0), (0, 1), (1, 2), (2, 0)]),
    'two triangles + BRIDGE': (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (2, 3)]),
}

print('Exact flow-polynomial values F(G,k) (number of nowhere-zero Z_k flows):')
res = {}
for name, (n, e) in graphs.items():
    res[name] = {k: count_flows(n, e, k) for k in (2, 3, 4, 5)}
    print(f'  {name:26s}', res[name])

# sanity checks against known closed forms
assert res['K4'][4] == 6 and res['K4'][5] == 24            # (k-1)(k-2)(k-3)
assert res['Petersen'][4] == 0 and res['Petersen'][5] == 240  # Petersen: no 4-flow, 240 5-flows
assert res['theta(3 parallel)'][5] == 12                      # (k-1)(k-2)
assert all(v == 0 for v in res['two triangles + BRIDGE'].values())

# Naive 'exact_numeric_verifier' acceptance: zero approximation, exact integer arithmetic,
# every bridgeless instance in the finite test-set has F(G,5) > 0.
bridgeless = [g for g in graphs if 'BRIDGE' not in g]
all_pass = all(res[g][5] > 0 for g in bridgeless)
print()
print('Bridgeless instances checked:', len(bridgeless), '| all have a nowhere-zero 5-flow:', all_pass)
print('=> A finite exact-arithmetic check passes the stated criteria ('
      '"exact algebraic/numeric verification with zero approximation").')
print('   Yet it proves nothing about the universal claim (infinitely many graphs; Tutte 5-flow conjecture is open).')
print('   The spec also never fixes: graph class (simple/multi/loops), flow group (Z vs Z_5),')
print('   or which certificate format (counterexample vs proof) the verifier accepts.')
print('   Petersen: F(4)=0 and F(5)=240, so tightness of 5 is only visible if k is pinned down explicitly.')
