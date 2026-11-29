#!/usr/bin/env python3
"""
Vérificateur Tier 1 (Exact sur GF(2)) — PHYS-0001 : Codes correcteurs quantiques CSS / qLDPC.
Vérifie exactement :
1. Matrices binaires H_X et H_Z de même nombre de colonnes n (qubits physiques),
2. Commutation symplectique exacte H_X * H_Z^T == 0 (mod 2),
3. Rang exact sur GF(2) par élimination de Gauss -> qubits logiques k = n - rank(H_X) - rank(H_Z),
4. Poids maximal des générateurs (LDPC check) et taux de codage k/n.

Usage :
  python verifiers/phys-0001-qldpc/verify.py verifiers/phys-0001-qldpc/example_steane_7_1_3.json
"""

from __future__ import annotations

import json
import pathlib
import sys
from typing import Any


def gf2_rank(matrix: list[list[int]]) -> int:
    if not matrix:
        return 0
    rows = [row[:] for row in matrix]
    n_rows = len(rows)
    n_cols = len(rows[0])
    rank = 0
    for col in range(n_cols):
        pivot = None
        for r in range(rank, n_rows):
            if rows[r][col] % 2 == 1:
                pivot = r
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for r in range(n_rows):
            if r != rank and rows[r][col] % 2 == 1:
                rows[r] = [(rows[r][c] ^ rows[rank][c]) for c in range(n_cols)]
        rank += 1
    return rank


def verify_css_code(payload: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    HX = [[int(v) % 2 for v in row] for row in payload["H_X"]]
    HZ = [[int(v) % 2 for v in row] for row in payload["H_Z"]]
    max_weight_limit = int(payload.get("max_weight_limit", 6))

    if not HX or not HZ:
        return False, {"error": "H_X et H_Z doivent être non vides"}

    n = len(HX[0])
    if any(len(r) != n for r in HX) or any(len(r) != n for r in HZ):
        return False, {"error": "Toutes les lignes de H_X et H_Z doivent avoir la même longueur n"}

    # Vérifier H_X @ H_Z^T == 0 (mod 2)
    commutation_violations = 0
    for rx in HX:
        for rz in HZ:
            dot = sum(a & b for a, b in zip(rx, rz)) % 2
            if dot != 0:
                commutation_violations += 1

    rx_rank = gf2_rank(HX)
    rz_rank = gf2_rank(HZ)
    k = n - rx_rank - rz_rank

    max_row_weight = max(max(sum(r) for r in HX), max(sum(r) for r in HZ))
    max_col_weight = max(
        max(sum(HX[r][c] for r in range(len(HX))) for c in range(n)),
        max(sum(HZ[r][c] for r in range(len(HZ))) for c in range(n)),
    )

    ok = commutation_violations == 0 and k >= 1 and max_row_weight <= max_weight_limit
    report = {
        "problem_id": "PHYS-0001",
        "adapter": "exact_numeric_verifier",
        "code_name": payload.get("name", "unnamed"),
        "n_physical_qubits": n,
        "k_logical_qubits": k,
        "rate_k_over_n": round(k / n, 4),
        "rank_HX": rx_rank,
        "rank_HZ": rz_rank,
        "commutation_violations": commutation_violations,
        "max_generator_weight": max_row_weight,
        "max_qubit_degree": max_col_weight,
        "max_weight_limit": max_weight_limit,
        "verified": ok,
    }
    return ok, report


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: python verify.py <submission.json>")
        return 2
    path = pathlib.Path(sys.argv[1])
    payload = json.loads(path.read_text(encoding="utf-8"))
    ok, report = verify_css_code(payload)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
