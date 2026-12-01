from itertools import combinations

V = frozenset(range(16))
D = (1, 2, 4, 8, 15)
N = {x: frozenset(x ^ d for d in D) for x in V}


def independent(vertices):
    return all(y not in N[x] for x, y in combinations(vertices, 2))


def witnesses(a, b):
    return sorted(v for v in V.difference(a, b)
                  if all(x in N[v] for x in a)
                  and all(y not in N[v] for y in b))


assert all(x not in N[x] for x in V)
assert all((x in N[y]) == (y in N[x]) for x in V for y in V)
triangles = sum(y in N[x] and z in N[x] and z in N[y]
                for x, y, z in combinations(sorted(V), 3))
assert triangles == 0
print(f'Clebsch graph: {len(V)} vertices, {sum(map(len, N.values())) // 2} edges, {triangles} triangles')
for size in range(5):
    checked = failed = 0
    for vertices in combinations(sorted(V), size):
        for mask in range(1 << size):
            a = tuple(v for i, v in enumerate(vertices) if mask & (1 << i))
            if not independent(a):
                continue
            b = tuple(v for i, v in enumerate(vertices) if not mask & (1 << i))
            checked += 1
            failed += not witnesses(a, b)
    print(f'|A|+|B|={size}: {checked - failed}/{checked} admissible patterns pass; {failed} fail')
    if size <= 2:
        assert failed == 0
    if size == 4:
        assert failed > 0

a, b = (1, 2, 4), (0,)
common = sorted(set.intersection(*(set(N[x]) for x in a)))
assert independent(a) and common == [0] and not witnesses(a, b)
print(f'Explicit failure: A={a}, B={b}; common neighbors of A={common}, legal witnesses={witnesses(a, b)}')
