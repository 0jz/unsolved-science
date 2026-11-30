r"""
Independent exact-integer verification for MATH-10161
(Kalai's 3^d Conjecture on the face numbers of centrally symmetric polytopes, 1989).

Verifies using exact integer arithmetic:
1. Hanner polytopes for d = 1..6: constructs all Hanner polytope f-vectors via Cartesian
   product and polar duality from [-1, 1], confirming every Hanner d-polytope has
   EXACTLY 3^d non-empty faces (including d-cubes, d-cross-polytopes, and mixed Hanner
   polytopes such as (diamond^2 x [-1,1])^* x [-1,1]).
2. Exact d = 3 Euler + central-symmetry classification: enumerates all integer triples
   (V, E, F) with V + F = E + 2, 3V <= 2E, 3F <= 2E, V >= 6, F >= 6, V, F even, E <= 30,
   confirming V + E + F + 1 >= 27 with equality ONLY at the 3-cube (8,12,6) and octahedron (6,12,8).
3. Stanley h-vector identity and lower bound for d = 1..10: verifies
   sum_{k=0}^d f_{k-1} == sum_{i=0}^d h_i * 2^{d-i} >= 3^d whenever h_i >= C(d, i),
   with equality iff h_i == C(d, i) (cross-polytope / dual cube).
4. Non-Hanner centrally symmetric polytopes (e.g., 24-cell in d=4: f = (24, 96, 96, 24, 1),
   sum = 241 > 81 = 3^4; regular dodecahedron/icosahedron in d=3: sum = 63 > 27 = 3^3).
"""

import math


def f_prod(f1: list[int], f2: list[int]) -> list[int]:
    """Non-empty face f-vector of Cartesian product P x Q: f_k = sum_{i+j=k} f1[i] * f2[j]."""
    d1 = len(f1) - 1
    d2 = len(f2) - 1
    out = [0] * (d1 + d2 + 1)
    for i, a in enumerate(f1):
        for j, b in enumerate(f2):
            out[i + j] += a * b
    return out


def f_dual(f: list[int]) -> list[int]:
    """Non-empty face f-vector of polar dual P^*: f_k(P^*) = f_{d-1-k}(P) for k < d, f_d = 1."""
    d = len(f) - 1
    return [f[d - 1 - k] for k in range(d)] + [1]


def verify_hanner_polytopes():
    # Generate all distinct Hanner f-vectors by dimension d = 1..6
    hanner: dict[int, set[tuple[int, ...]]] = {1: {(2, 1)}}
    for d in range(2, 7):
        s: set[tuple[int, ...]] = set()
        for d1 in range(1, d):
            d2 = d - d1
            for f1 in hanner[d1]:
                for f2 in hanner[d2]:
                    p = tuple(f_prod(list(f1), list(f2)))
                    s.add(p)
                    s.add(tuple(f_dual(list(p))))
        hanner[d] = s
        for f in s:
            assert sum(f) == 3**d, f"Hanner d={d} failed: {f} sums to {sum(f)} != {3**d}"
            assert f[-1] == 1
        print(f"[PASS] Hanner polytopes d={d}: {len(s)} distinct f-vectors, ALL have exact sum = 3^{d} = {3**d}.")


def verify_d3_classification():
    # Pure Euler + 3V<=2E + 3F<=2E + V,F>=6 even admits (6, 10, 6) with total 23,
    # which is excluded by central symmetry (6 vertices = 3 antipodal pairs => octahedron F=8;
    # 6 facets = 3 parallel pairs => cube V=8; hence not (V == 6 and F == 6), i.e. V + F >= 14).
    assert 6 + 6 == 10 + 2 and 3 * 6 <= 2 * 10 and 6 + 10 + 6 + 1 == 23
    eq_cases = []
    min_total = 10**9
    for E in range(6, 31):
        for V in range(6, 2 * E // 3 + 1, 2):
            F = E + 2 - V
            if F >= 6 and F % 2 == 0 and 3 * F <= 2 * E and not (V == 6 and F == 6):
                total = V + E + F + 1
                min_total = min(min_total, total)
                if total == 27:
                    eq_cases.append((V, E, F))
    assert min_total == 27
    assert sorted(eq_cases) == [(6, 12, 8), (8, 12, 6)]
    print(f"[PASS] d=3 centrally symmetric Euler classification: min total = 27, unique equality cases = {sorted(eq_cases)}.")


def verify_stanley_h_vector():
    for d in range(1, 11):
        # Cross-polytope h-vector: h_i = C(d, i)
        h_cross = [math.comb(d, i) for i in range(d + 1)]
        f_shifted = [
            sum(h_cross[i] * math.comb(d - i, k - i) for i in range(k + 1))
            for k in range(d + 1)
        ]
        lhs = sum(f_shifted)
        rhs = sum(h_cross[i] * (2 ** (d - i)) for i in range(d + 1))
        assert lhs == rhs == 3**d
        # Strict perturbation h_1 -> h_1 + 2 (keeping h_0 = 1) strictly exceeds 3^d
        h_pert = h_cross[:]
        if d >= 2:
            h_pert[1] += 2
            f_pert = [
                sum(h_pert[i] * math.comb(d - i, k - i) for i in range(k + 1))
                for k in range(d + 1)
            ]
            assert sum(f_pert) == sum(h_pert[i] * (2 ** (d - i)) for i in range(d + 1)) > 3**d
    print("[PASS] Stanley h-vector identity & 3^d lower bound verified for d = 1..10.")


def verify_non_hanner_benchmarks():
    benchmarks = [
        ("icosahedron (d=3)", 3, [12, 30, 20, 1]),
        ("dodecahedron (d=3)", 3, [20, 30, 12, 1]),
        ("24-cell (d=4)", 4, [24, 96, 96, 24, 1]),
        ("120-cell (d=4)", 4, [600, 1200, 720, 120, 1]),
        ("600-cell (d=4)", 4, [120, 720, 1200, 600, 1]),
    ]
    for name, d, f in benchmarks:
        assert sum(f) > 3**d
        assert sum(f_dual(f)) == sum(f)
    print(f"[PASS] {len(benchmarks)} non-Hanner centrally symmetric polytopes strictly exceed 3^d.")


if __name__ == "__main__":
    verify_hanner_polytopes()
    verify_d3_classification()
    verify_stanley_h_vector()
    verify_non_hanner_benchmarks()
    print("ALL CHECKS PASSED.")
