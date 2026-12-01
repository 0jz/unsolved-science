import itertools
import math
from fractions import Fraction


def build_hypercube(n: int) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]]]:
    num_vertices = 1 << n
    undirected_edges: list[tuple[int, int]] = []
    directed_arcs: list[tuple[int, int]] = []
    for u in range(num_vertices):
        for d in range(n):
            v = u ^ (1 << d)
            directed_arcs.append((u, v))
            if u < v:
                undirected_edges.append((u, v))
    return num_vertices, undirected_edges, directed_arcs


def simple_paths_ordered(
    src: int,
    dst: int,
    n: int,
    used_edges: set[tuple[int, int]],
    arc_disjoint: bool,
) -> list[list[tuple[int, int]]]:
    results: list[list[tuple[int, int]]] = []

    def dfs(cur: int, visited: int, path: list[tuple[int, int]]) -> None:
        if cur == dst:
            results.append(list(path))
            return
        neighbors = []
        for d in range(n):
            nxt = cur ^ (1 << d)
            if (visited >> nxt) & 1:
                continue
            key = (cur, nxt) if arc_disjoint else (min(cur, nxt), max(cur, nxt))
            if key in used_edges:
                continue
            neighbors.append(((nxt ^ dst).bit_count(), nxt))
        neighbors.sort()
        for _, nxt in neighbors:
            path.append((cur, nxt))
            dfs(nxt, visited | (1 << nxt), path)
            path.pop()

    dfs(src, 1 << src, [])
    results.sort(key=len)
    return results


def is_routable(perm: tuple[int, ...], n: int, arc_disjoint: bool) -> bool:
    pairs = [(u, perm[u]) for u in range(1 << n) if perm[u] != u]
    pairs.sort(key=lambda p: (p[0] ^ p[1]).bit_count(), reverse=True)
    used: set[tuple[int, int]] = set()

    def backtrack(idx: int) -> bool:
        if idx == len(pairs):
            return True
        src, dst = pairs[idx]
        for path in simple_paths_ordered(src, dst, n, used, arc_disjoint):
            keys = [
                arc if arc_disjoint else (min(arc[0], arc[1]), max(arc[0], arc[1]))
                for arc in path
            ]
            if len(set(keys)) != len(keys):
                continue
            used.update(keys)
            if backtrack(idx + 1):
                return True
            used.difference_update(keys)
        return False

    return backtrack(0)


def dim_order_path(src: int, dst: int, n: int) -> list[tuple[int, int]]:
    arcs: list[tuple[int, int]] = []
    cur = src
    for d in range(n):
        if ((cur ^ dst) >> d) & 1:
            nxt = cur ^ (1 << d)
            arcs.append((cur, nxt))
            cur = nxt
    return arcs


def verify_valiant_fractional(perm: list[int], n: int) -> tuple[Fraction, Fraction, Fraction]:
    num_vertices = 1 << n
    weight = Fraction(1, num_vertices)
    p1_load: dict[tuple[int, int], Fraction] = {}
    p2_load: dict[tuple[int, int], Fraction] = {}
    for u in range(num_vertices):
        for d in range(n):
            arc = (u, u ^ (1 << d))
            p1_load[arc] = Fraction(0, 1)
            p2_load[arc] = Fraction(0, 1)

    for x in range(num_vertices):
        y = perm[x]
        net_flow = [Fraction(0, 1) for _ in range(num_vertices)]
        for r in range(num_vertices):
            p1 = dim_order_path(x, r, n)
            p2 = dim_order_path(r, y, n)
            for u, v in p1:
                p1_load[(u, v)] += weight
                net_flow[u] += weight
                net_flow[v] -= weight
            for u, v in p2:
                p2_load[(u, v)] += weight
                net_flow[u] += weight
                net_flow[v] -= weight
        for v in range(num_vertices):
            expected = Fraction(0, 1)
            if x != y:
                if v == x:
                    expected = Fraction(1, 1)
                elif v == y:
                    expected = Fraction(-1, 1)
            assert net_flow[v] == expected

    totals = [p1_load[a] + p2_load[a] for a in p1_load]
    assert all(val == Fraction(1, 1) for val in totals)
    return max(p1_load.values()), max(p2_load.values()), max(totals)


def main() -> None:
    print("=== MATH-10249 Spec Audit Quantitative Proof ===")
    print("\n[1] Super-exponential search-space barrier for exact_numeric_verifier:")
    for n in range(1, 6):
        nv, ue, da = build_hypercube(n)
        perms = math.factorial(nv)
        print(f"  n={n}: |V|={nv:2d}, |E_undir|={len(ue):2d}, |A_dir|={len(da):3d}, |S_(2^n)|={perms:.3e}")

    print("\n[2] Edge-disjointness ambiguity (arc-disjoint vs undirected-edge-disjoint):")
    for n in (1, 2):
        perms = list(itertools.permutations(range(1 << n)))
        arc_ok = sum(1 for p in perms if is_routable(p, n, arc_disjoint=True))
        undir_ok = sum(1 for p in perms if is_routable(p, n, arc_disjoint=False))
        print(f"  n={n}: arc-disjoint={arc_ok}/{len(perms)}, undirected-edge-disjoint={undir_ok}/{len(perms)}")
        assert arc_ok == len(perms)
        assert undir_ok < len(perms)

    nv2, ue2, da2 = build_hypercube(2)
    bit_comp_q2 = tuple(x ^ 3 for x in range(nv2))
    min_hops_q2 = sum((u ^ bit_comp_q2[u]).bit_count() for u in range(nv2))
    print(
        f"  n=2 bit-complement witness: required hops={min_hops_q2}, "
        f"undirected edges={len(ue2)} (impossible), directed arcs={len(da2)} "
        f"(routable={is_routable(bit_comp_q2, 2, arc_disjoint=True)})"
    )

    print("\n[3] Fractional / cut-capacity bypass (exact Valiant two-phase routing):")
    for n in (2, 3, 4):
        nv = 1 << n
        mask = nv - 1
        bit_comp = [x ^ mask for x in range(nv)]
        shuffled = [(5 * x + 3) & mask for x in range(nv)]
        for label, perm in (("bit-complement", bit_comp), ("affine-bijection", shuffled)):
            p1, p2, tot = verify_valiant_fractional(perm, n)
            print(
                f"  n={n} ({label}): max_phase1={p1}, max_phase2={p2}, "
                f"exact_total_arc_load={tot} (all {n * nv} arcs == 1)"
            )

    print("\n[4] Bounded-verifier bypass summary:")
    print("  A solver limited to n <= 2 achieves 26/26 (100%) on bounded exact verification,")
    print("  yet leaves n >= 4 (|S_16| = 2.09e13) and the universal (for all n) claim unproven.")


if __name__ == "__main__":
    main()
