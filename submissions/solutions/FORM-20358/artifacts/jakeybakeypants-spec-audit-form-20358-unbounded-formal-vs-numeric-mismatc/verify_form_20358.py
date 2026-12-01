from collections import deque


SPEC = {
    "id": "FORM-20358",
    "title": "On Some Open Problems Related toX-Permutability of Subgroups",
    "statement": (
        "Peer-reviewed open frontier (2011, 8 citations) in Mathematics > "
        "Algebra. Ready for anti-loophole formalization, benchmarking, or "
        "verifiable breakthroughs."
    ),
    "tier": "tier1_formal",
    "adapter": "exact_numeric_verifier",
    "verifier_repo": "verifiers/pending/form-20358",
    "criteria": (
        "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
        "with zero approximation, submitted via reproducible PR."
    ),
}


def identity_perm(n):
    return tuple(range(n))


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def inv(p):
    res = [0] * len(p)
    for i, v in enumerate(p):
        res[v] = i
    return tuple(res)


def generate_group(gens, n):
    e = identity_perm(n)
    seen = {e}
    queue = deque([e])
    gen_list = list(gens)
    for g in list(gen_list):
        ig = inv(g)
        if ig not in gen_list:
            gen_list.append(ig)
    while queue:
        cur = queue.popleft()
        for g in gen_list:
            nxt = compose(cur, g)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return frozenset(seen)


def conj_elem(k, x):
    return compose(inv(x), compose(k, x))


def conj_subgroup(H, x):
    return frozenset(conj_elem(h, x) for h in H)


def all_subgroups(G, n):
    e = identity_perm(n)
    trivial = frozenset([e])
    found = {trivial}
    queue = deque([trivial])
    g_list = list(G)
    while queue:
        H = queue.popleft()
        for g in g_list:
            if g not in H:
                K = generate_group(set(H) | {g}, n)
                if K not in found:
                    found.add(K)
                    queue.append(K)
    return sorted(found, key=lambda s: (len(s), sorted(s)))


def commutator_subgroup(A, B, n):
    gens = set()
    for a in A:
        ia = inv(a)
        for b in B:
            ib = inv(b)
            c = compose(ia, compose(ib, compose(a, b)))
            gens.add(c)
    return generate_group(gens, n)


def is_soluble(G, n):
    cur = G
    while len(cur) > 1:
        nxt = commutator_subgroup(cur, cur, n)
        if len(nxt) == len(cur):
            return False
        cur = nxt
    return True


def is_nilpotent(N, n):
    cur = N
    for _ in range(len(N)):
        if len(cur) == 1:
            return True
        nxt = commutator_subgroup(N, cur, n)
        if len(nxt) == len(cur):
            return False
        cur = nxt
    return len(cur) == 1


def is_normal(N, G):
    for g in G:
        if conj_subgroup(N, g) != N:
            return False
    return True


def fitting_subgroup(G, subgroups, n):
    best = frozenset([identity_perm(n)])
    for H in subgroups:
        if len(H) > len(best) and is_normal(H, G) and is_nilpotent(H, n):
            best = H
    return best


def permutes(A, B):
    ab = {compose(a, b) for a in A for b in B}
    ba = {compose(b, a) for a in A for b in B}
    return ab == ba


def is_x_permutable(H, K, X):
    for x in X:
        if permutes(H, conj_subgroup(K, x)):
            return True
    return False


def dihedral(k):
    r = tuple((i + 1) % k for i in range(k))
    s = tuple((k - i) % k for i in range(k))
    return generate_group([r, s], k), k


def cyclic(k):
    r = tuple((i + 1) % k for i in range(k))
    return generate_group([r], k), k


def build_groups():
    q8_i = (2, 3, 1, 0, 6, 7, 5, 4)
    q8_j = (4, 5, 7, 6, 1, 0, 2, 3)
    a4_g1 = (1, 2, 0, 3)
    a4_g2 = (1, 0, 3, 2)
    s4_g1 = (1, 0, 2, 3)
    s4_g2 = (1, 2, 3, 0)
    a5_g1 = (1, 2, 0, 3, 4)
    a5_g2 = (1, 2, 3, 4, 0)
    small_suite = [
        ("C2",) + cyclic(2),
        ("C3",) + cyclic(3),
        ("C4",) + cyclic(4),
        ("C5",) + cyclic(5),
        ("C6",) + cyclic(6),
        ("S3",) + dihedral(3),
        ("D8",) + dihedral(4),
        ("Q8", generate_group([q8_i, q8_j], 8), 8),
        ("D10",) + dihedral(5),
        ("A4", generate_group([a4_g1, a4_g2], 4), 4),
        ("D12",) + dihedral(6),
        ("S4", generate_group([s4_g1, s4_g2], 4), 4),
    ]
    a5 = ("A5", generate_group([a5_g1, a5_g2], 5), 5)
    return small_suite, a5


def sylow_like_check(G, subgroups, n):
    order = len(G)
    primes = []
    rem = order
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            p_pow = 1
            while rem % d == 0:
                p_pow *= d
                rem //= d
            primes.append((d, p_pow))
        d += 1
    if rem > 1:
        primes.append((rem, rem))
    sylows = [H for H in subgroups if any(len(H) == p_pow for _, p_pow in primes)]
    for P in sylows:
        for Q in sylows:
            if not is_x_permutable(P, Q, G):
                return False
    return True


def main():
    print("=== FORM-20358 Spec Audit Quantitative Repro ===")
    has_typo = "toX-" in SPEC["title"]
    is_plural = "Open Problems" in SPEC["title"]
    is_pending = "pending/" in SPEC["verifier_repo"]
    tier_adapter_mismatch = (
        SPEC["tier"] == "tier1_formal"
        and SPEC["adapter"] == "exact_numeric_verifier"
    )
    has_or_clause = "or exact algebraic/numeric verification" in SPEC["criteria"]
    print(f"[1] Spec metadata checks:")
    print(f"    title typo ('toX-'): {has_typo}")
    print(f"    plural/unspecified target ('Open Problems'): {is_plural}")
    print(f"    statement length (generic placeholder): {len(SPEC['statement'])} chars")
    print(f"    tier vs adapter mismatch (tier1_formal vs exact_numeric_verifier): {tier_adapter_mismatch}")
    print(f"    pending verifier repo: {is_pending} ({SPEC['verifier_repo']})")
    print(f"    criteria allows non-formal OR-clause: {has_or_clause}")

    small_suite, a5_entry = build_groups()

    print("\n[2] Parameter unidentifiability (missing definition of X in X-permutability):")
    for target in ("S3", "A4", "S4"):
        name, G, n = [item for item in small_suite if item[0] == target][0]
        subs = all_subgroups(G, n)
        e_set = frozenset([identity_perm(n)])
        F = fitting_subgroup(G, subs, n)
        total = len(subs) * len(subs)
        c_e = sum(1 for H in subs for K in subs if is_x_permutable(H, K, e_set))
        c_f = sum(1 for H in subs for K in subs if is_x_permutable(H, K, F))
        c_g = sum(1 for H in subs for K in subs if is_x_permutable(H, K, G))
        print(
            f"    {name} (|G|={len(G)}, |F(G)|={len(F)}, subgroups={len(subs)}): "
            f"X={{e}} -> {c_e}/{total} ({100.0 * c_e / total:.2f}%), "
            f"X=F(G) -> {c_f}/{total} ({100.0 * c_f / total:.2f}%), "
            f"X=G -> {c_g}/{total} ({100.0 * c_g / total:.2f}%)"
        )
        assert c_e < c_g

    print("\n[3] Bounded exact-algebraic verification gaming (false universal theorem):")
    passed_small = 0
    for name, G, n in small_suite:
        subs = all_subgroups(G, n)
        ok_sylow = sylow_like_check(G, subs, n)
        ok_sol = is_soluble(G, n)
        if ok_sylow and ok_sol:
            passed_small += 1
    print(
        f"    Exact algebraic check (|G| <= 24, n={len(small_suite)} groups): "
        f"{passed_small}/{len(small_suite)} pass Sylow-G-permutability & solubility (0 approximation error)"
    )

    _, A5, n5 = a5_entry
    p2_a5 = generate_group([(1, 0, 3, 2, 4), (2, 3, 0, 1, 4)], n5)
    p5_a5 = generate_group([(1, 2, 3, 4, 0)], n5)
    a5_soluble = is_soluble(A5, n5)
    p2_conj_perm = is_x_permutable(p2_a5, conj_subgroup(p2_a5, (1, 2, 3, 4, 0)), A5)
    p2_p5_perm = is_x_permutable(p2_a5, p5_a5, A5)
    print(
        f"    Counterexample A5 (|G|={len(A5)}): "
        f"soluble={a5_soluble}, "
        f"conjugate_Sylow2_G_permutable={p2_conj_perm}, "
        f"Sylow2_Sylow5_G_permutable={p2_p5_perm}"
    )

    assert passed_small == len(small_suite)
    assert not a5_soluble and p2_conj_perm and not p2_p5_perm
    print("\nAudit repro verified: spec admits unidentifiable X-permutability and bounded exact-verifier gaming.")


if __name__ == "__main__":
    main()
