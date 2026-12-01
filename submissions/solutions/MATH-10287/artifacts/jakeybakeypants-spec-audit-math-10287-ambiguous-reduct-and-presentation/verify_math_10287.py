import itertools
import math


def check_syntactic_reducts():
    print("=== 1. Syntactic Signature Reducts (L' <= L) ===")
    for m in [1, 2, 3, 4]:
        print(f"  |L| = {m}: max syntactic reducts = 2^{m} = {2**m} (trivially finite for all L-structures)")


def check_unquotiented_definable_relations():
    print("\n=== 2. Unquotiented 0-Definable Relations on M={0,1}, L=empty ===")
    cumulative = 0
    for k in range(1, 6):
        orbits = set()
        for t in itertools.product([0, 1], repeat=k):
            flipped = tuple(1 - bit for bit in t)
            orbits.add(min(t, flipped))
        n_orbits = len(orbits)
        n_definable = 2**n_orbits
        cumulative += n_definable
        print(
            f"  arity k={k}: Aut(M)-orbits={n_orbits}, "
            f"0-definable k-ary relations=2^{n_orbits}={n_definable}, cumulative={cumulative}"
        )
    print("  Result: countably infinite across arities k >= 1, trivializing the answer to NO.")


def perm_compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def closure(gens, n):
    ident = tuple(range(n))
    group = {ident}
    frontier = [ident]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = perm_compose(cur, g)
            if nxt not in group:
                group.add(nxt)
                frontier.append(nxt)
    return frozenset(group)


def minimal_generators(group, n):
    ident = tuple(range(n))
    gens = []
    cur = {ident}
    for p in sorted(group):
        if p not in cur:
            gens.append(p)
            cur = closure(gens, n)
            if len(cur) == len(group):
                break
    return tuple(gens)


def graph_automorphisms(n, edges):
    edge_set = frozenset(tuple(sorted(e)) for e in edges)
    auts = []
    for perm in itertools.permutations(range(n)):
        ok = True
        for i in range(n):
            for j in range(i + 1, n):
                if ((i, j) in edge_set) != (tuple(sorted((perm[i], perm[j]))) in edge_set):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            auts.append(perm)
    return frozenset(auts)


def is_homogeneous_graph(n, edges):
    edge_set = frozenset(tuple(sorted(e)) for e in edges)
    auts = graph_automorphisms(n, edges)
    for k in range(1, n):
        subsets = list(itertools.combinations(range(n), k))
        for s1 in subsets:
            for s2 in subsets:
                for map_s1_to_s2 in itertools.permutations(s2):
                    partial_iso = True
                    for a in range(k):
                        for b in range(a + 1, k):
                            e1 = tuple(sorted((s1[a], s1[b]))) in edge_set
                            e2 = tuple(sorted((map_s1_to_s2[a], map_s1_to_s2[b]))) in edge_set
                            if e1 != e2:
                                partial_iso = False
                                break
                        if not partial_iso:
                            break
                    if partial_iso:
                        if not any(all(g[s1[idx]] == map_s1_to_s2[idx] for idx in range(k)) for g in auts):
                            return False
    return True


def count_supergroups(H, n):
    all_perms = list(itertools.permutations(range(n)))
    seen = {H: minimal_generators(H, n)}
    queue = [H]
    while queue:
        G = queue.pop()
        if len(G) == math.factorial(n):
            continue
        gens = seen[G]
        covered = set(G)
        for p in all_perms:
            if p in covered:
                continue
            for g in G:
                covered.add(perm_compose(g, p))
            G_new = closure(gens + (p,), n)
            if G_new not in seen:
                seen[G_new] = minimal_generators(G_new, n)
                queue.append(G_new)
    return sorted(len(G) for G in seen)


def check_closed_supergroup_reducts():
    print("\n=== 3. First-Order Reducts Modulo Interdefinability (Aut(M) <= G <= Sym(M)) ===")
    cases = [
        ("C_4 = K_{2,2}", 4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("C_5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        ("2K_3", 6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]),
    ]
    for name, n, edges in cases:
        hom = is_homogeneous_graph(n, edges)
        auts = graph_automorphisms(n, edges)
        orders = count_supergroups(auts, n)
        print(
            f"  {name} (|V|={n}, homogeneous={hom}): |Aut|={len(auts)}, "
            f"closed supergroup reducts={len(orders)} (group orders: {orders})"
        )
    print("  Result: every finite structure trivially has finitely many reducts (<= |Sub(Sym(M))|).")


if __name__ == "__main__":
    check_syntactic_reducts()
    check_unquotiented_definable_relations()
    check_closed_supergroup_reducts()
