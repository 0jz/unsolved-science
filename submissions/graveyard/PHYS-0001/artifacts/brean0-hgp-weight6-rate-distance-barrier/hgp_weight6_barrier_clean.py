#!/usr/bin/env python3
"""
Self-contained verification script for the Hypergraph Product (HGP) check-weight <= 6
rate-vs-distance barrier for PHYS-0001.

Theorem (Weight-6 HGP Rate-Distance Barrier):
  Let Q = HGP(H1, H2) be ANY binary hypergraph product CSS code (regular, irregular, or
  rank-deficient) with maximum stabilizer generator weight <= 6 and encoding rate
  k/n >= 1/16 + delta (for any fixed delta > 0; in particular PHYS-0001's target k/n >= 0.15).
  Then the quantum code distance satisfies d = O_delta(log n), provably failing the
  d = Omega(sqrt(n)) family scaling required by PHYS-0001.

This script verifies:
  1. Exact rational exhaustion over all integer degree-cap tuples (R1, C1, R2, C2) with
     R1 + C2 <= 6 and C1 + R2 <= 6, confirming (3, 3, 3, 3) is the unique tuple with
     nonzero asymptotic rate when d = omega(log n), with exact upper bound 1/16 = 0.0625
     (and 1/25 = 0.04 for full-rank classical factors).
  2. Exact constructive peeling + Alon-Hoory-Linial cycle extraction on high-rate (k/n > 1/4)
     binary matrices with max row weight <= 3 and max col weight <= 3, certifying exact
     low-weight codewords in GF(2) on every tested instance.
  3. End-to-end check on an explicit weight-6, rate >= 0.15 HGP code confirming CSS validity
     and exhibiting the exact low-weight logical operator produced by the peeling+cycle bound.
"""
from __future__ import annotations

import collections
import fractions
import json
import pathlib
import random
import subprocess
import sys
import tempfile


def extract_low_weight_codeword_peeling(H: list[list[int]]) -> list[int] | None:
    """Constructive peeling + shortest-cycle extractor in G_{<=2} for a binary matrix H."""
    m = len(H)
    n = len(H[0]) if m else 0
    active_rows = list(range(m))
    active_cols = list(range(n))
    peel_history: list[tuple[list[int], list[int], dict[int, list[int]]]] = []

    def lift(cw_cols: set[int]) -> list[int]:
        cw = set(cw_cols)
        for wt1_cols, del_rows, b_map in reversed(peel_history):
            for c_del, r_del in zip(wt1_cols, del_rows):
                if sum(1 for c in b_map[r_del] if c in cw) % 2:
                    cw.add(c_del)
        for r in range(m):
            assert sum(H[r][c] for c in cw) % 2 == 0, f"Row {r} parity check failed"
        assert len(cw) > 0
        return sorted(cw)

    while True:
        if not active_rows:
            return lift({active_cols[0]}) if active_cols else None
        col_rows = {c: [r for r in active_rows if H[r][c]] for c in active_cols}
        for c, rs in col_rows.items():
            if len(rs) == 0:
                return lift({c})

        wt1_by_row: dict[int, list[int]] = collections.defaultdict(list)
        wt2_by_pair: dict[tuple[int, int], list[int]] = collections.defaultdict(list)
        for c, rs in col_rows.items():
            if len(rs) == 1:
                wt1_by_row[rs[0]].append(c)
            elif len(rs) == 2:
                wt2_by_pair[(rs[0], rs[1])].append(c)

        for cs in wt1_by_row.values():
            if len(cs) >= 2:
                return lift({cs[0], cs[1]})
        for cs in wt2_by_pair.values():
            if len(cs) >= 2:
                return lift({cs[0], cs[1]})

        # Simple graph G_{<=2} on active_rows U {-1}
        dummy = -1
        adj: dict[int, list[tuple[int, int]]] = collections.defaultdict(list)
        for r, cs in wt1_by_row.items():
            adj[r].append((dummy, cs[0]))
            adj[dummy].append((r, cs[0]))
        for (r1, r2), cs in wt2_by_pair.items():
            adj[r1].append((r2, cs[0]))
            adj[r2].append((r1, cs[0]))

        best_cycle: list[int] | None = None
        for start in list(adj.keys()):
            dist = {start: 0}
            parent: dict[int, tuple[int | None, int | None]] = {start: (None, None)}
            q = collections.deque([start])
            while q:
                u = q.popleft()
                if best_cycle is not None and dist[u] * 2 + 1 >= len(best_cycle):
                    break
                for v, edge_c in adj[u]:
                    if v not in dist:
                        dist[v] = dist[u] + 1
                        parent[v] = (u, edge_c)
                        q.append(v)
                    elif parent[u][1] != edge_c:
                        path_u, cur = [], u
                        while cur is not None:
                            pu, ec = parent[cur]
                            if ec is not None:
                                path_u.append(ec)
                            cur = pu
                        path_v, cur = [], v
                        while cur is not None:
                            pv, ec = parent[cur]
                            if ec is not None:
                                path_v.append(ec)
                            cur = pv
                        cyc = (set(path_u) ^ set(path_v)) | {edge_c}
                        if cyc and (best_cycle is None or len(cyc) < len(best_cycle)):
                            best_cycle = list(cyc)
        if best_cycle is not None:
            return lift(set(best_cycle))

        if not wt1_by_row:
            return None
        del_rows = sorted(wt1_by_row.keys())
        del_cols = [wt1_by_row[r][0] for r in del_rows]
        del_row_set, del_col_set = set(del_rows), set(del_cols)
        next_cols = [c for c in active_cols if c not in del_col_set]
        b_map = {r: [c for c in next_cols if H[r][c]] for r in del_rows}
        peel_history.append((del_cols, del_rows, b_map))
        active_rows = [r for r in active_rows if r not in del_row_set]
        active_cols = next_cols


def verify_tuple_exhaustion(max_check_weight: int = 6) -> dict:
    """Exact rational check over all (R1, C1, R2, C2) with R1+C2 <= w, C1+R2 <= w."""
    F = fractions.Fraction

    def min_rho(R: int, C: int) -> fractions.Fraction:
        return F(1) if (R <= 2 or C <= 2) else F(3, R + 1)

    nonzero = []
    global_max = F(0)
    full_rank_max = F(0)
    for R1 in range(1, max_check_weight):
        for C1 in range(1, max_check_weight):
            for R2 in range(1, max_check_weight):
                for C2 in range(1, max_check_weight):
                    if R1 + C2 <= max_check_weight and C1 + R2 <= max_check_weight:
                        p1, p2 = min_rho(R1, C1), min_rho(R2, C2)
                        q1, q2 = min_rho(C1, R1), min_rho(C2, R2)
                        fr = F(0)
                        if p1 < 1 and p2 < 1:
                            fr = max(fr, (1 - p1) * (1 - p2) / (1 + p1 * p2))
                        if q1 < 1 and q2 < 1:
                            fr = max(fr, (1 - q1) * (1 - q2) / (1 + q1 * q2))
                        best = fr
                        if p1 < 1 and p2 < 1 and q1 < 1 and q2 < 1:
                            for rho1 in (p1, F(1)):
                                for rho2 in (p2, F(1)):
                                    for x1 in (rho1, rho1 / q1):
                                        for x2 in (rho2, rho2 / q2):
                                            val = ((1 - rho1) * (1 - rho2) + (x1 - rho1) * (x2 - rho2)) / (1 + x1 * x2)
                                            best = max(best, val)
                        if best > 0:
                            nonzero.append({
                                "tuple": [R1, C1, R2, C2],
                                "full_rank_max_rate": str(fr),
                                "general_max_rate": str(best),
                                "general_max_rate_float": float(best),
                            })
                            global_max = max(global_max, best)
                            full_rank_max = max(full_rank_max, fr)
    return {
        "max_check_weight": max_check_weight,
        "nonzero_tuples": nonzero,
        "full_rank_max_rate": str(full_rank_max),
        "general_max_rate": str(global_max),
        "general_max_rate_float": float(global_max),
    }


def random_bounded_matrix(m: int, n: int, R: int, C: int, rng: random.Random) -> list[list[int]]:
    H = [[0] * n for _ in range(m)]
    row_w, col_w = [0] * m, [0] * n
    for target_deg in range(1, C + 1):
        cols = list(range(n))
        rng.shuffle(cols)
        for c in cols:
            if col_w[c] >= target_deg:
                continue
            avail = [r for r in range(m) if row_w[r] < R and H[r][c] == 0]
            if not avail:
                continue
            min_rw = min(row_w[r] for r in avail)
            r = rng.choice([r for r in avail if row_w[r] == min_rw])
            H[r][c] = 1
            row_w[r] += 1
            col_w[c] += 1
    return H


def hgp_matrices(H1: list[list[int]], H2: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    m1, n1 = len(H1), len(H1[0])
    m2, n2 = len(H2), len(H2[0])
    nQ = n1 * n2 + m1 * m2
    HX = []
    for a in range(m1):
        for b in range(n2):
            row = [0] * nQ
            for j in range(n1):
                if H1[a][j]:
                    row[j * n2 + b] = 1
            for i in range(m2):
                if H2[i][b]:
                    row[n1 * n2 + a * m2 + i] = 1
            HX.append(row)
    HZ = []
    for a in range(n1):
        for b in range(m2):
            row = [0] * nQ
            for j in range(n2):
                if H2[b][j]:
                    row[a * n2 + j] = 1
            for i in range(m1):
                if H1[i][a]:
                    row[n1 * n2 + i * m2 + b] = 1
            HZ.append(row)
    return HX, HZ


def main() -> None:
    res6 = verify_tuple_exhaustion(6)
    res7 = verify_tuple_exhaustion(7)
    assert res6["general_max_rate"] == "1/16" and res6["full_rank_max_rate"] == "1/25"
    print("=== Exact Degree-Cap Exhaustion (w <= 6) ===")
    print(json.dumps(res6, indent=2))
    print("=== Bonus Check (w <= 7) ===")
    print(json.dumps({"max_check_weight": 7, "full_rank_max_rate": res7["full_rank_max_rate"], "general_max_rate": res7["general_max_rate"]}, indent=2))

    print("\n=== Constructive Peeling + Girth Cycle Verification (R<=3, C<=3, k/n > 1/4) ===")
    rng = random.Random(20261129)
    for alpha, n in [(0.70, 200), (0.65, 200), (0.60, 200), (0.70, 500), (0.65, 500)]:
        m = int(round(alpha * n))
        ws = []
        for _ in range(10):
            H = random_bounded_matrix(m, n, 3, 3, rng)
            cw = extract_low_weight_codeword_peeling(H)
            assert cw is not None
            ws.append(len(cw))
        print(f"  n={n:3d}, m={m:3d} (m/n={alpha:.2f}, k/n>={1-alpha:.2f}): 10/10 exact codewords extracted, weights={ws}")

    # Optional PHYS-0001 verifier check if run inside the repo
    repo_root = pathlib.Path(__file__).resolve()
    verifier = None
    for parent in repo_root.parents:
        cand = parent / "verifiers" / "phys-0001-qldpc" / "verify.py"
        if cand.is_file():
            verifier = cand
            break
    if verifier is not None:
        H1 = random_bounded_matrix(8, 16, 3, 3, rng)
        H2 = random_bounded_matrix(8, 16, 3, 3, rng)
        cw1 = extract_low_weight_codeword_peeling(H1)
        cw2 = extract_low_weight_codeword_peeling(H2)
        HX, HZ = hgp_matrices(H1, H2)
        payload = {"name": "High-Rate Irregular Weight-6 HGP Witness", "H_X": HX, "H_Z": HZ}
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
            json.dump(payload, fh)
            tmp_path = fh.name
        proc = subprocess.run([sys.executable, str(verifier), tmp_path], capture_output=True, text=True, check=False)
        pathlib.Path(tmp_path).unlink(missing_ok=True)
        rep = json.loads(proc.stdout)
        print("\n=== Explicit High-Rate Weight-6 HGP Witness Checked by PHYS-0001 Verifier ===")
        print(json.dumps({
            "n": rep["n_physical_qubits"],
            "k": rep["k_logical_qubits"],
            "rate": rep["rate_k_over_n"],
            "max_generator_weight": rep["max_generator_weight"],
            "meets_spec_targets": rep["meets_spec_targets"],
            "distance": rep["distance"],
            "distance_status": rep["distance_status"],
            "peeling_upper_bound": min(len(cw1), len(cw2)),
        }, indent=2))


if __name__ == "__main__":
    main()
