from collections import deque
from itertools import combinations, product


def is_oriented_graph(edges: set[tuple[int, int]]) -> bool:
    return all(u != v and (v, u) not in edges for u, v in edges)


def directed_n1_n2(adj: list[set[int]], src: int) -> tuple[int, int]:
    n1 = adj[src]
    n2 = set()
    for u in n1:
        for w in adj[u]:
            if w != src and w not in n1:
                n2.add(w)
    return len(n1), len(n2)


def undirected_d1_d2(undir: list[set[int]], src: int) -> tuple[int, int]:
    dist = [-1] * len(undir)
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        for w in undir[u]:
            if dist[w] == -1:
                dist[w] = dist[u] + 1
                q.append(w)
    return sum(d == 1 for d in dist), sum(d == 2 for d in dist)


def build_undir(n: int, adj: list[set[int]]) -> list[set[int]]:
    undir = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[u].add(v)
            undir[v].add(u)
    return undir


def main() -> None:
    print("=== MATH-10267 Spec Audit Proof ===")

    empty_edges: set[tuple[int, int]] = set()
    assert is_oriented_graph(empty_edges)
    print("[Loophole 1: Empty graph] n=0 is a valid oriented graph with 0 satisfying vertices.")

    print("[Loophole 2: Missing 'finite' quantifier] Finite prefixes G_N of (N, <):")
    for n in (10, 50, 100):
        edges = {(i, j) for i in range(n) for j in range(i + 1, n)}
        assert is_oriented_graph(edges)
        adj = [set() for _ in range(n)]
        for i, j in edges:
            adj[i].add(j)
        failing = 0
        for i in range(n):
            d1, d2 = directed_n1_n2(adj, i)
            assert d1 == n - 1 - i and d2 == 0
            if d2 < d1:
                failing += 1
        print(f"  N={n:3d}: {failing}/{n} vertices fail |N++(i)| >= |N+(i)|; only sink i={n-1} passes.")
    print("  In the infinite oriented graph (N, <), there is no sink: |N+(i)| = aleph_0, |N++(i)| = 0 for all i.")

    c3_adj = [{1}, {2}, {0}]
    c3_undir = build_undir(3, c3_adj)
    c3_dir_ok = sum(directed_n1_n2(c3_adj, v)[1] >= directed_n1_n2(c3_adj, v)[0] for v in range(3))
    c3_undir_ok = sum(undirected_d1_d2(c3_undir, v)[1] >= undirected_d1_d2(c3_undir, v)[0] for v in range(3))
    print(f"[Loophole 3: Undirected distance] C3 satisfying vertices: directed={c3_dir_ok}/3, undirected={c3_undir_ok}/3")

    pairs = list(combinations(range(4), 2))
    total = 0
    dir_fail_graphs = 0
    undir_fail_graphs = 0
    for choice in product((0, 1, 2), repeat=len(pairs)):
        total += 1
        adj = [set() for _ in range(4)]
        for (u, v), c in zip(pairs, choice):
            if c == 1:
                adj[u].add(v)
            elif c == 2:
                adj[v].add(u)
        undir = build_undir(4, adj)
        if not any(directed_n1_n2(adj, v)[1] >= directed_n1_n2(adj, v)[0] for v in range(4)):
            dir_fail_graphs += 1
        if not any(undirected_d1_d2(undir, v)[1] >= undirected_d1_d2(undir, v)[0] for v in range(4)):
            undir_fail_graphs += 1
    print(f"  n=4 exhaustive ({total} oriented graphs): directed failures={dir_fail_graphs}, undirected failures={undir_fail_graphs} (all 64 tournaments)")


if __name__ == "__main__":
    main()
