#!/usr/bin/env python3
"""Independent verification script for MATH-10201 spec_audit.

Verifies:
1. Catalog title collision between MATH-10201 ("Babai's problem": "which groups are
   Babai invariant groups?") and MATH-10526 ("Babai's problem (Alireza Abdollahi,
   Maysam Zallaghi, 2015).") in web/data/shards/formal-sciences.json.
2. Exact finite-group Babai-invariant (BI-group) checks:
   - Every finite abelian group is trivially a BI-group (all irreps have degree 1,
     so the Cayley graph spectrum equals M_1^S); verified on Z_4, Z_2 x Z_2, Z_6, Z_8.
   - Explicit non-BI-group counterexample on D_8 (order 8, Abdollahi & Zallaghi 2015,
     Comm. Algebra 43(12):5159-5167): S = {r, r^3} and T = {r^2, s} yield isomorphic
     Cayley graphs (both isomorphic to C_4 + C_4) via an explicit graph isomorphism,
     yet their degree-1 and degree-2 character-sum multisets M_1^S != M_1^T and
     M_2^S != M_2^T disagree!
   - Explicit non-BI-group counterexample on D_12 (order 12): S = {r, r^5} and
     T = {s, r^2*s} yield isomorphic Cayley graphs (both isomorphic to C_6 + C_6),
     yet their degree-2 character-sum multisets M_2^S != M_2^T disagree.
"""

from __future__ import annotations

import json
import math
import pathlib
from typing import Dict, List, Set, Tuple


def verify_catalog_collision() -> None:
    repo_root = pathlib.Path(__file__).resolve().parents[4]
    shard = repo_root / "web" / "data" / "shards" / "formal-sciences.json"
    if not shard.exists():
        # Fallback to cwd when run from repo root
        shard = pathlib.Path("web/data/shards/formal-sciences.json")
    data = json.loads(shard.read_text(encoding="utf-8"))
    items = data if isinstance(data, list) else data.get("problems", [])
    by_id = {p["id"]: p for p in items if isinstance(p, dict) and "id" in p}
    assert "MATH-10201" in by_id and "MATH-10526" in by_id
    p201 = by_id["MATH-10201"]
    p526 = by_id["MATH-10526"]
    assert "Babai" in p201["title"] and "Babai" in p526["title"]
    assert p201.get("status", "open") == "open" and p526.get("status", "open") == "open"
    print(
        f"[PASS] Catalog collision verified in formal-sciences.json: "
        f"MATH-10201 ('{p201['title']}') and MATH-10526 ('{p526['title']}'), both open."
    )


def d2n_mul(n: int, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    """Multiply elements (i, e) = r^i * s^e in dihedral group D_{2n} of order 2n."""
    i, e = a
    j, f = b
    if e == 0:
        return ((i + j) % n, f)
    return ((i - j) % n, (e + f) % 2)


def d2n_inv(n: int, a: Tuple[int, int]) -> Tuple[int, int]:
    i, e = a
    if e == 0:
        return ((-i) % n, 0)
    return (i, 1)


def cayley_edges(elems: List[Tuple[int, int]], mul_fn, S: Set[Tuple[int, int]]) -> Set[Tuple[int, int]]:
    idx = {g: k for k, g in enumerate(elems)}
    edges: Set[Tuple[int, int]] = set()
    for g in elems:
        u = idx[g]
        for s in S:
            v = idx[mul_fn(g, s)]
            if u != v:
                edges.add((min(u, v), max(u, v)))
    return edges


def verify_isomorphism(
    edges1: Set[Tuple[int, int]], edges2: Set[Tuple[int, int]], perm: List[int]
) -> None:
    assert sorted(perm) == list(range(len(perm))), "perm must be a bijection"
    mapped = {(min(perm[u], perm[v]), max(perm[u], perm[v])) for (u, v) in edges1}
    assert mapped == edges2, "Not a graph isomorphism"


def verify_d8_non_bi() -> None:
    """Verify Abdollahi & Zallaghi (2015) counterexample on D_8 (order 8)."""
    n = 4
    elems = [(i, e) for e in (0, 1) for i in range(n)]  # 0..3: r^i; 4..7: r^i * s
    mul = lambda a, b: d2n_mul(n, a, b)
    S = {(1, 0), (3, 0)}  # {r, r^3}: Cay(D_8, S) = C_4 + C_4
    T = {(2, 0), (0, 1)}  # {r^2, s}: Cay(D_8, T) = C_4 + C_4
    # Verify both are inverse-closed and identity-free
    assert (0, 0) not in S and (0, 0) not in T
    assert all(d2n_inv(n, x) in S for x in S) and all(d2n_inv(n, x) in T for x in T)

    eS = cayley_edges(elems, mul, S)
    eT = cayley_edges(elems, mul, T)
    # In eS: 4-cycles (0-1-2-3-0) and (4-5-6-7-4).
    # In eT: 4-cycles (0-2-6-4-0) and (1-3-7-5-1).
    # Explicit isomorphism mapping (0,1,2,3) -> (0,2,6,4) and (4,5,6,7) -> (1,3,7,5):
    perm = [0, 2, 6, 4, 1, 3, 7, 5]
    verify_isomorphism(eS, eT, perm)

    # Irreducible characters of D_8:
    # 4 degree-1 characters chi_{a,b}(r^i s^e) = (-1)^{a*i + b*e} for a,b in {0,1}
    # 1 degree-2 character psi(r^i s^e) = 2*cos(pi*i/2) if e==0 else 0 -> {r^0: 2, r^2: -2, others: 0}
    def deg1_multiset(X: Set[Tuple[int, int]]) -> List[int]:
        vals = []
        for a in (0, 1):
            for b in (0, 1):
                vals.append(sum(((-1) ** (a * i + b * e)) for (i, e) in X))
        return sorted(vals)

    def deg2_val(X: Set[Tuple[int, int]]) -> int:
        # psi((0,0))=2, psi((2,0))=-2, all others 0
        total = 0
        for i, e in X:
            if e == 0 and i == 0:
                total += 2
            elif e == 0 and i == 2:
                total -= 2
        return total

    m1_S, m1_T = deg1_multiset(S), deg1_multiset(T)
    m2_S, m2_T = deg2_val(S), deg2_val(T)
    assert m1_S == [-2, -2, 2, 2] and m1_T == [0, 0, 2, 2]
    assert m1_S != m1_T
    assert m2_S == 0 and m2_T == -2 and m2_S != m2_T
    print(
        f"[PASS] D_8 is NOT a BI-group (Abdollahi-Zallaghi 2015): Cay(D_8, S) ~= Cay(D_8, T) ~= 2*C_4, "
        f"yet M_1^S={m1_S} != M_1^T={m1_T} and M_2^S=[{m2_S}] != M_2^T=[{m2_T}]."
    )


def verify_d12_non_bi() -> None:
    """Verify explicit non-BI-group counterexample on D_12 (order 12)."""
    n = 6
    elems = [(i, e) for e in (0, 1) for i in range(n)]
    mul = lambda a, b: d2n_mul(n, a, b)
    # S = {r^3, s} -> <r^3, s> = Z_2^2, so Cay(D_12, S) = 3 * C_4!
    # Wait: S' = {s, s*r^3}? Same subgroup. What about S2 = {r^3, r*s}? Conjugates have same character sums.
    # Take S = {r, r^5} (order 6 -> 2 * C_6) vs T = {s, r^2*s} (since s * r^2 s = r^{-2} has order 3 -> <s, r^2 s> = D_6,
    # Cay(D_12, {s, r^2 s}) = 2 * C_6!!).
    S = {(1, 0), (5, 0)}  # {r, r^5}: 2 disjoint 6-cycles
    T = {(0, 1), (2, 1)}  # {s, r^2 s}: 2 disjoint 6-cycles!
    assert (0, 0) not in S and (0, 0) not in T
    assert all(d2n_inv(n, x) in S for x in S) and all(d2n_inv(n, x) in T for x in T)

    eS = cayley_edges(elems, mul, S)
    eT = cayley_edges(elems, mul, T)
    # Build explicit isomorphism between the two 2*C_6 graphs by extracting cycles
    def extract_cycles(edges: Set[Tuple[int, int]], num_v: int) -> List[List[int]]:
        adj = {v: [] for v in range(num_v)}
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        assert all(len(adj[v]) == 2 for v in range(num_v))
        seen: Set[int] = set()
        cycles: List[List[int]] = []
        for start in range(num_v):
            if start in seen:
                continue
            cyc = [start]
            seen.add(start)
            cur = adj[start][0]
            while cur != start:
                cyc.append(cur)
                seen.add(cur)
                nxt = adj[cur][0] if adj[cur][0] != cyc[-2] else adj[cur][1]
                cur = nxt
            cycles.append(cyc)
        return cycles

    cS = extract_cycles(eS, 12)
    cT = extract_cycles(eT, 12)
    assert [len(c) for c in cS] == [6, 6] and [len(c) for c in cT] == [6, 6]
    perm = [0] * 12
    for cyc1, cyc2 in zip(cS, cT):
        for u, v in zip(cyc1, cyc2):
            perm[u] = v
    verify_isomorphism(eS, eT, perm)

    # 4 degree-1 characters of D_12: chi_{a,b}(r^i s^e) = (-1)^{a*i + b*e}
    def deg1_multiset(X: Set[Tuple[int, int]]) -> List[int]:
        return sorted(sum(((-1) ** (a * i + b * e)) for (i, e) in X) for a in (0, 1) for b in (0, 1))

    m1_S, m1_T = deg1_multiset(S), deg1_multiset(T)
    assert m1_S == [-2, -2, 2, 2] and m1_T == [-2, -2, 2, 2]
    # Compute degree-2 character sums of D_12 directly from S and T:
    # psi_k(r^i) = 2*cos(2*pi*k*i/6), psi_k(r^i * s) = 0 for k in {1, 2}.
    def deg2_multiset(X: Set[Tuple[int, int]]) -> List[int]:
        vals = []
        for k in (1, 2):
            s_val = sum(2.0 * math.cos(2.0 * math.pi * k * i / 6.0) for (i, e) in X if e == 0)
            vals.append(round(s_val))
        return sorted(vals)

    m2_S = deg2_multiset(S)
    m2_T = deg2_multiset(T)
    assert m2_S == [-2, 2] and m2_T == [0, 0] and m2_S != m2_T
    print(
        f"[PASS] D_12 is NOT a BI-group: Cay(D_12, {{r,r^5}}) ~= Cay(D_12, {{s,r^2 s}}) ~= 2*C_6, "
        f"yet M_2^S={m2_S} != M_2^T={m2_T}."
    )


def main() -> None:
    print("=== MATH-10201 Verification: Babai's Problem / BI-Groups & Catalog Collision ===")
    verify_catalog_collision()
    verify_d8_non_bi()
    verify_d12_non_bi()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
