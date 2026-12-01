import itertools, math


def gamma(n, edges):
    nb = [1 << v for v in range(n)]
    for u, v in edges:
        nb[u] |= 1 << v
        nb[v] |= 1 << u
    full = (1 << n) - 1
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            m = 0
            for v in S:
                m |= nb[v]
            if m == full:
                return k
    return 0


def bondage(n, edges):
    # b(G) = min |F|, F subset of E, with gamma(G-F) > gamma(G).
    # Minimum over a set with no members when G has no edges -> None (= +infinity).
    g0 = gamma(n, edges)
    for k in range(1, len(edges) + 1):
        for rem in itertools.combinations(edges, k):
            rs = set(rem)
            rest = [e for e in edges if e not in rs]
            if gamma(n, rest) > g0:
                return k
    return None


def max_deg(n, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return max(d) if n else 0


def all_graph_classes(n):
    pairs = list(itertools.combinations(range(n), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    perms = list(itertools.permutations(range(n)))
    pmaps = []
    for p in perms:
        pmaps.append([idx[tuple(sorted((p[a], p[b])))] for a, b in pairs])
    seen = set()
    reps = []
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        orbit = set()
        bits = [i for i in range(len(pairs)) if mask >> i & 1]
        for pm in pmaps:
            m2 = 0
            for i in bits:
                m2 |= 1 << pm[i]
            orbit.add(m2)
        seen |= orbit
        reps.append([pairs[i] for i in bits])
    return reps


print('=== Part 1: exhaustive exact check, all graphs n<=5 (up to isomorphism) ===')
total = 0
worst = 0.0
undefined = []
for n in range(1, 6):
    for edges in all_graph_classes(n):
        total += 1
        D = max_deg(n, edges)
        b = bondage(n, edges)
        if b is None:
            undefined.append((n, len(edges)))
            continue
        worst = max(worst, b / D)
print('graph classes checked:', total)
print('max b(G)/Delta(G) over graphs with >=1 edge:', worst, '(conjectured bound 1.5)')
print('edgeless graphs (b = min over a set with no members):', undefined)

print()
print('=== Part 2: the statement as written covers edgeless graphs ===')
for n in (1, 2, 3):
    b = bondage(n, [])
    D = 0
    conv_inf = (math.inf if b is None else b) <= 1.5 * D
    conv_zero = 0 <= 1.5 * D
    print(f'n={n}: Delta=0, b=min over no members. Convention b=+inf -> b<=1.5*Delta is {conv_inf}; convention b=0 -> {conv_zero}')
print('The truth value of the universal claim for "a graph" depends on an unstated convention.')

print()
print('=== Part 3: the bound is tight at Delta=2 (cycles), so there is no slack ===')
for n in range(3, 11):
    edges = [(i, (i + 1) % n) for i in range(n)]
    b = bondage(n, edges)
    print(f'C_{n}: b={b}, 1.5*Delta={1.5 * 2}, equality={b == 3}')

print()
print('RESULT: a finite exact enumeration passes trivially (max ratio <= 1.5) and satisfies the stated')
print('"exact numeric verification" criterion without bearing on the universal conjecture.')
print('Edgeless graphs make the statement convention-dependent (True vs False).')
