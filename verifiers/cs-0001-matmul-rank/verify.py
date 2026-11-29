#!/usr/bin/env python3
"""
Vérificateur Tier 1 (Exact / Symbolique) — CS-0001 : Multiplication matricielle rapide.
Vérifie en arithmétique rationnelle EXACTE (fractions.Fraction, zéro erreur flottante)
qu'une décomposition tensorielle (U, V, W) de rang R calcule exactement le produit
de deux matrices (M x K) * (K x N) -> (M x N).

Usage :
  python verifiers/cs-0001-matmul-rank/verify.py verifiers/cs-0001-matmul-rank/example_strassen_2x2.json
"""

from __future__ import annotations

import fractions
import json
import pathlib
import sys
from typing import Any


def to_frac(val: Any) -> fractions.Fraction:
    return fractions.Fraction(str(val))


def verify_tensor_decomposition(payload: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    M = int(payload["m"])
    K = int(payload["k"])
    N = int(payload["n"])
    U = payload["U"]  # shape [R][M][K]
    V = payload["V"]  # shape [R][K][N]
    W = payload["W"]  # shape [R][M][N]

    if not (len(U) == len(V) == len(W)) or len(U) == 0:
        return False, {"error": "U, V et W doivent avoir le même rang R > 0"}

    R = len(U)
    # Conversion exacte en fractions
    Uf = [[[to_frac(U[r][i][j]) for j in range(K)] for i in range(M)] for r in range(R)]
    Vf = [[[to_frac(V[r][i][j]) for j in range(N)] for i in range(K)] for r in range(R)]
    Wf = [[[to_frac(W[r][i][j]) for j in range(N)] for i in range(M)] for r in range(R)]

    # Vérifier l'identité tensorielle exacte :
    # sum_r U[r, a, b] * V[r, c, d] * W[r, e, f] == delta(a, e) * delta(b, c) * delta(d, f)
    mismatches = 0
    first_mismatch = None

    for a in range(M):
        for b in range(K):
            for c in range(K):
                for d in range(N):
                    for e in range(M):
                        for f in range(N):
                            expected = fractions.Fraction(1 if (a == e and b == c and d == f) else 0)
                            actual = sum(Uf[r][a][b] * Vf[r][c][d] * Wf[r][e][f] for r in range(R))
                            if actual != expected:
                                mismatches += 1
                                if first_mismatch is None:
                                    first_mismatch = {
                                        "indices": [a, b, c, d, e, f],
                                        "expected": str(expected),
                                        "actual": str(actual),
                                    }

    naive_rank = M * K * N
    ok = mismatches == 0
    report = {
        "problem_id": "CS-0001",
        "adapter": "exact_numeric_verifier",
        "dimensions": f"({M}x{K}) * ({K}x{N})",
        "rank": R,
        "naive_rank": naive_rank,
        "beats_naive": R < naive_rank,
        "exact_identity_verified": ok,
        "mismatches": mismatches,
        "first_mismatch": first_mismatch,
    }
    return ok, report


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: python verify.py <submission.json>")
        return 2
    path = pathlib.Path(sys.argv[1])
    payload = json.loads(path.read_text(encoding="utf-8"))
    ok, report = verify_tensor_decomposition(payload)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
