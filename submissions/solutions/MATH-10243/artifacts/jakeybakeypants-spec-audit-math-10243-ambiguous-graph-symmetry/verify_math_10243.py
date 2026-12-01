from itertools import permutations

VERTICES = tuple(range(6))
TRIANGLES = {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)}
PRISM = TRIANGLES | {(0, 3), (1, 4), (2, 5)}


def measure(edges):
    arcs = edges | {(v, u) for u, v in edges}
    automorphisms = [
        p for p in permutations(VERTICES)
        if {(p[u], p[v]) for u, v in arcs} == arcs
    ]
    vertex_orbits = {
        frozenset(p[u] for p in automorphisms) for u in VERTICES
    }
    arc_orbits = {
        frozenset((p[u], p[v]) for p in automorphisms) for u, v in arcs
    }

    def reachable(start):
        seen = {start}
        pending = [start]
        while pending:
            u = pending.pop()
            for v in VERTICES:
                if (u, v) in arcs and v not in seen:
                    seen.add(v)
                    pending.append(v)
        return frozenset(seen)

    components = {reachable(u) for u in VERTICES}
    longest_path = next(
        size for size in range(len(VERTICES), 0, -1)
        if any(
            all(arc in arcs for arc in zip(path, path[1:]))
            for path in permutations(VERTICES, size)
        )
    )
    return (
        len(automorphisms),
        tuple(sorted(map(len, vertex_orbits))),
        tuple(sorted(map(len, arc_orbits))),
        tuple(sorted(map(len, components))),
        longest_path,
    )


def main():
    for name, edges, expected in (
        ('Two disjoint triangles', TRIANGLES, (72, (6,), (12,), (3, 3), 3)),
        ('Triangular prism', PRISM, (12, (6,), (6, 12), (6,), 6)),
    ):
        result = measure(edges)
        if result != expected:
            raise AssertionError((name, result, expected))
        automorphisms, vertices, arcs, components, path = result
        print(f'{name}: {automorphisms} automorphisms, vertex orbit sizes {vertices}, '
              f'directed-edge orbit sizes {arcs}, component sizes {components}, '
              f'longest simple path {path}/{len(VERTICES)} vertices')


if __name__ == '__main__':
    main()
