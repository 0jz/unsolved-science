from collections import deque
from itertools import combinations


SPEC = {
    "id": "FORM-21211",
    "title": "On two open problems in vertex-transitive graphs",
    "domain": "Formal Sciences",
    "field": "Mathematics",
    "subfield": "Algebra",
    "statement": (
        "Peer-reviewed open frontier (2012, 0 citations) in Mathematics > Algebra. "
        "Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/form-21211",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
        "compute_runs_on": "contributor_local",
    },
}


def build_circulant(n: int, gens: tuple[int, ...]) -> list[set[int]]:
    adj = [set() for _ in range(n)]
    for u in range(n):
        for g in gens:
            v1 = (u + g) % n
            v2 = (u - g) % n
            if v1 != u:
                adj[u].add(v1)
                adj[v1].add(u)
            if v2 != u:
                adj[u].add(v2)
                adj[v2].add(u)
    return adj


def build_kneser(n: int, k: int) -> tuple[list[set[int]], list[tuple[int, ...]]]:
    verts = list(combinations(range(n), k))
    m = len(verts)
    adj = [set() for _ in range(m)]
    for i in range(m):
        si = set(verts[i])
        for j in range(i + 1, m):
            if si.isdisjoint(verts[j]):
                adj[i].add(j)
                adj[j].add(i)
    return adj, verts


def is_connected(adj: list[set[int]]) -> bool:
    n = len(adj)
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == n


def has_hamiltonian(adj: list[set[int]], require_cycle: bool) -> bool:
    n = len(adj)
    if n < 3 and require_cycle:
        return False
    visited = [False] * n
    visited[0] = True

    def dfs(u: int, depth: int) -> bool:
        if depth == n:
            return (0 in adj[u]) if require_cycle else True
        for v in adj[u]:
            if not visited[v]:
                visited[v] = True
                if dfs(v, depth + 1):
                    return True
                visited[v] = False
        return False

    return dfs(0, 1)


def is_automorphism(adj: list[set[int]], perm: list[int]) -> bool:
    n = len(adj)
    for u in range(n):
        pu = perm[u]
        mapped_nbrs = {perm[v] for v in adj[u]}
        if mapped_nbrs != adj[pu]:
            return False
    return True


def is_semiregular_automorphism(adj: list[set[int]], perm: list[int]) -> bool:
    n = len(adj)
    if not is_automorphism(adj, perm):
        return False
    visited = [False] * n
    cycle_lengths = set()
    for i in range(n):
        if not visited[i]:
            length = 0
            cur = i
            while not visited[cur]:
                visited[cur] = True
                cur = perm[cur]
                length += 1
            cycle_lengths.add(length)
    return len(cycle_lengths) == 1 and next(iter(cycle_lengths)) > 1


def main() -> None:
    print("=== FORM-21211 Specification Audit Repro ===")
    v = SPEC["verification"]
    criteria_lower = v["criteria"].lower()
    has_disjunctive_criteria = (" or " in criteria_lower) and ("exact algebraic/numeric" in criteria_lower)
    is_pending_verifier = "pending" in v["verifier_repo"]
    is_local_only = v["compute_runs_on"] == "contributor_local"
    is_generic_template = "Ready for anti-loophole formalization" in SPEC["statement"]
    mentions_multiple_problems = "two open problems" in SPEC["title"].lower()

    print(f"[1] Generic placeholder statement (no formal claim): {is_generic_template} (len={len(SPEC['statement'])} chars)")
    print(f"[2] Title cites multiple unspecified problems: {mentions_multiple_problems} ('{SPEC['title']}')")
    print(f"[3] Verifier unimplemented / pending: {is_pending_verifier} ('{v['verifier_repo']}')")
    print(f"[4] Tier/Adapter mismatch: tier='{v['tier']}' vs adapter='{v['adapter']}'")
    print(f"[5] Disjunctive criteria + local-only execution: disjunctive={has_disjunctive_criteria}, local_only={is_local_only}")

    circulant_count = 0
    circulant_ham_cycle = 0
    circulant_semiregular = 0

    for n in range(3, 11):
        half = n // 2
        candidates = list(range(1, half + 1))
        for r in range(1, len(candidates) + 1):
            for gens in combinations(candidates, r):
                adj = build_circulant(n, gens)
                if not is_connected(adj):
                    continue
                circulant_count += 1
                if has_hamiltonian(adj, require_cycle=True):
                    circulant_ham_cycle += 1
                shift_perm = [(i + 1) % n for i in range(n)]
                if is_semiregular_automorphism(adj, shift_perm):
                    circulant_semiregular += 1

    print("\n[6] Exact Finite Verification Trap (Zero-Approximation Search on Connected Circulants, n=3 to 10):")
    print(f"    Connected circulants checked : {circulant_count}")
    print(f"    Hamiltonian cycle verified   : {circulant_ham_cycle}/{circulant_count} ({100.0 * circulant_ham_cycle / circulant_count:.1f}%)")
    print(f"    Semiregular aut verified     : {circulant_semiregular}/{circulant_count} ({100.0 * circulant_semiregular / circulant_count:.1f}%)")

    petersen_adj, petersen_verts = build_kneser(5, 2)
    petersen_connected = is_connected(petersen_adj)
    petersen_ham_path = has_hamiltonian(petersen_adj, require_cycle=False)
    petersen_ham_cycle = has_hamiltonian(petersen_adj, require_cycle=True)

    vert_index = {v_tuple: idx for idx, v_tuple in enumerate(petersen_verts)}
    five_cycle_perm = []
    for a, b in petersen_verts:
        na, nb = (a + 1) % 5, (b + 1) % 5
        mapped = (min(na, nb), max(na, nb))
        five_cycle_perm.append(vert_index[mapped])
    petersen_semiregular = is_semiregular_automorphism(petersen_adj, five_cycle_perm)

    print("\n[7] Exact Counterexample Missed by Bounded/Restricted Sampling: Petersen Graph KG(5,2) (n=10):")
    print(f"    Vertices={len(petersen_adj)}, Regularity={len(petersen_adj[0])}, Connected={petersen_connected}")
    print(f"    Exact Hamiltonian path exists  : {petersen_ham_path}")
    print(f"    Exact Hamiltonian cycle exists : {petersen_ham_cycle} (FALSIFIES naive universal Hamiltonian-cycle claim)")
    print(f"    Exact (2,5)-semiregular aut    : {petersen_semiregular}")

    loophole_confirmed = (
        is_generic_template
        and mentions_multiple_problems
        and is_pending_verifier
        and has_disjunctive_criteria
        and circulant_ham_cycle == circulant_count
        and not petersen_ham_cycle
    )
    print(f"\nAUDIT RESULT: loophole_confirmed={loophole_confirmed}")
    assert loophole_confirmed


if __name__ == "__main__":
    main()
