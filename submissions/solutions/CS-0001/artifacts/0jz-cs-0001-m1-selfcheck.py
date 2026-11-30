#!/usr/bin/env python3
"""Independent exact self-check for the 0jz CS-0001.M1 tensor certificates.

This script deliberately does NOT import verifiers/cs-0001-matmul-rank/verify.py.
It recomputes the trilinear identity from scratch in fractions.Fraction, checks the
rank and exact rational coefficients, and pins the upstream source/artifact hashes.

Usage: python submissions/solutions/CS-0001/artifacts/0jz-cs-0001-m1-selfcheck.py
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from fractions import Fraction
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent

CASES = [
    {
        "file": "0jz-cs-0001-m1-rank48-payload.json",
        "n": 4,
        "expected_rank": 48,
        "best_known_rank": 48,
        "source_sha256": "5e6c6488e9982961d8d476dcc09972ce7de7a74a1deb0c913fbd309679ba2c49",
        "artifact_sha256": "d88a44a05a5984ee4f88acc0933ce3f4a725a1287a2f5186d47300b5addc226d",
    },
    {
        "file": "0jz-cs-0001-m1-rank93-payload.json",
        "n": 5,
        "expected_rank": 93,
        "best_known_rank": 93,
        "source_sha256": "087fcb6c29dbfc3d376536e0a86a316b6f710c7e83ac988db264267a74ca328e",
        "artifact_sha256": "7c6610b2194ef016eef82a84a1a76007044f0090116a1d2db7276ca81c5fdfb2",
    },
]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def matrix(raw: Any, n: int, label: str) -> list[list[Fraction]]:
    if not isinstance(raw, list) or len(raw) != n:
        raise ValueError(f"{label} must have {n} rows")
    out: list[list[Fraction]] = []
    for row in raw:
        if not isinstance(row, list) or len(row) != n:
            raise ValueError(f"{label} rows must have {n} columns")
        out.append([Fraction(str(v)) for v in row])
    return out


def check_case(case: dict[str, Any]) -> dict[str, Any]:
    path = HERE / case["file"]
    raw = path.read_bytes()
    # core.autocrlf may materialize CRLF on Windows; pin the LF-normalized bytes
    # that are stored in git and used by the builder's hash report.
    normalized = raw.replace(b"\r\n", b"\n")
    payload = json.loads(normalized.decode("utf-8"))
    n = case["n"]
    if (payload.get("m"), payload.get("k"), payload.get("n")) != (n, n, n):
        raise ValueError("dimension fields do not match the certificate")
    rank = len(payload["U"])
    if rank != case["expected_rank"] or len(payload["V"]) != rank or len(payload["W"]) != rank:
        raise ValueError("tensor rank is not the advertised rank")
    provenance = payload.get("provenance") or {}
    if provenance.get("source_sha256") != case["source_sha256"]:
        raise ValueError("upstream source hash mismatch")
    if sha256(normalized) != case["artifact_sha256"]:
        raise ValueError("artifact hash mismatch")

    U = [matrix(t, n, f"U[{r}]") for r, t in enumerate(payload["U"])]
    V = [matrix(t, n, f"V[{r}]") for r, t in enumerate(payload["V"])]
    W = [matrix(t, n, f"W[{r}]") for r, t in enumerate(payload["W"])]

    acc: dict[tuple[int, ...], Fraction] = {}
    for r in range(rank):
        u_nz = [(a, b, x) for a in range(n) for b in range(n) if (x := U[r][a][b])]
        v_nz = [(c, d, y) for c in range(n) for d in range(n) if (y := V[r][c][d])]
        w_nz = [(e, f, z) for e in range(n) for f in range(n) if (z := W[r][e][f])]
        for a, b, x in u_nz:
            for c, d, y in v_nz:
                xy = x * y
                for e, f, z in w_nz:
                    key = (a, b, c, d, e, f)
                    acc[key] = acc.get(key, Fraction(0)) + xy * z

    target = {(a, b, b, d, a, d) for a in range(n) for b in range(n) for d in range(n)}
    mismatches = 0
    first_mismatch = None
    for key in sorted(set(acc) | target):
        expected = Fraction(1 if key in target else 0)
        actual = acc.get(key, Fraction(0))
        if actual != expected:
            mismatches += 1
            if first_mismatch is None:
                first_mismatch = {
                    "indices": list(key),
                    "expected": str(expected),
                    "actual": str(actual),
                }

    ok = mismatches == 0
    if rank == case["best_known_rank"]:
        status = "matches_best_known"
    elif rank < case["best_known_rank"]:
        status = "new_record"
    else:
        status = "baseline_valid"
    return {
        "artifact": case["file"],
        "shape": f"{n}x{n}x{n}",
        "rank": rank,
        "exact_identity_verified": ok,
        "mismatches": mismatches,
        "first_mismatch": first_mismatch,
        "record_status": status if ok else "invalid",
        "source_sha256": case["source_sha256"],
        "artifact_sha256": case["artifact_sha256"],
        "source_url": provenance.get("source_url"),
    }


def main() -> int:
    results = [check_case(case) for case in CASES]
    report = {
        "checker": "0jz-cs-0001-m1-selfcheck",
        "method": "independent exact Fraction accumulation; no repository verifier import",
        "all_exact": all(r["exact_identity_verified"] for r in results),
        "results": results,
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report["all_exact"] else 1


if __name__ == "__main__":
    sys.exit(main())
