#!/usr/bin/env python3
"""
Build the Laderman 3x3 rank-23 decomposition for CS-0001.M2.

Source: Laderman, "A noncommutative algorithm for multiplying matrices
using 23 multiplications" (1976). Triads transcribed (machine-parsed,
not hand-typed) from the Lean formalization `matrix3_triads_23` in the
AFTD project, verified 06 Oct 2026:
  https://rainwangphy.github.io/aftd-platform/d/matrix3_tensor_rank_le_23_of_comm_ring/
  (see also arXiv:2610.01639, Sec. 1 and Sec. 7, upper bound 23).
That Lean proof checks the same 23 triads entry-by-entry with `ring`.

Format: each triad is (U, V, W), 3x3 integer matrices with entries
in {-1, 0, 1}. The product C = A*B is computed as
  C[i][j] = sum_r (sum_{k,l} U_r[k][l] * A[k][l])
                  * (sum_{k,l} V_r[k][l] * B[k][l]) * W_r[i][j]
with 23 multiplications and no floating point anywhere.

Operation count (computed below, not asserted): 23 multiplications,
28 additions to form the U linear combinations, 28 for V, and 42 to
accumulate the 9 output entries, total 98 additions / 121 scalar ops.
Naive 3x3 uses 27 multiplications and 18 additions. The 23
multiplications match the best known rank over Q (Laderman 1976,
repo verifier: matches_best_known); no claim is made that 98
additions is a proven minimum in total operations.

Run: python3 build_laderman23.py
Writes laderman23.json (the repo verifier payload) and prints the
operation count and an independent exact check on 20 random
integer matrices.
"""
from __future__ import annotations

import json
import pathlib
import random

TRIADS = [[[[1, 1, 1], [-1, -1, 0], [0, -1, -1]], [[0, 0, 0], [0, 1, 0], [0, 0, 0]], [[0, 1, 0], [0, 0, 0], [0, 0, 0]]], [[[1, 0, 0], [-1, 0, 0], [0, 0, 0]], [[0, -1, 0], [0, 1, 0], [0, 0, 0]], [[0, 0, 0], [1, 1, 0], [0, 0, 0]]], [[[0, 0, 0], [0, 1, 0], [0, 0, 0]], [[-1, 1, 0], [1, -1, -1], [-1, 0, 1]], [[0, 0, 0], [1, 0, 0], [0, 0, 0]]], [[[-1, 0, 0], [1, 1, 0], [0, 0, 0]], [[1, -1, 0], [0, 1, 0], [0, 0, 0]], [[0, 1, 0], [1, 1, 0], [0, 0, 0]]], [[[0, 0, 0], [1, 1, 0], [0, 0, 0]], [[-1, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 1, 0], [0, 1, 0], [0, 0, 0]]], [[[1, 0, 0], [0, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, 0]], [[1, 1, 1], [1, 1, 0], [1, 0, 1]]], [[[-1, 0, 0], [0, 0, 0], [1, 1, 0]], [[1, 0, -1], [0, 0, 1], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 1]]], [[[-1, 0, 0], [0, 0, 0], [1, 0, 0]], [[0, 0, 1], [0, 0, -1], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [1, 0, 1]]], [[[0, 0, 0], [0, 0, 0], [1, 1, 0]], [[-1, 0, 1], [0, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [0, 0, 1]]], [[[1, 1, 1], [0, -1, -1], [-1, -1, 0]], [[0, 0, 0], [0, 0, 1], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [0, 0, 0]]], [[[0, 0, 0], [0, 0, 0], [0, 1, 0]], [[-1, 0, 1], [1, -1, -1], [-1, 1, 0]], [[0, 0, 0], [0, 0, 0], [1, 0, 0]]], [[[0, 0, -1], [0, 0, 0], [0, 1, 1]], [[0, 0, 0], [0, 1, 0], [1, -1, 0]], [[0, 1, 0], [0, 0, 0], [1, 1, 0]]], [[[0, 0, 1], [0, 0, 0], [0, 0, -1]], [[0, 0, 0], [0, 1, 0], [0, -1, 0]], [[0, 0, 0], [0, 0, 0], [1, 1, 0]]], [[[0, 0, 1], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [1, 0, 0]], [[1, 1, 1], [1, 0, 1], [1, 1, 0]]], [[[0, 0, 0], [0, 0, 0], [0, 1, 1]], [[0, 0, 0], [0, 0, 0], [-1, 1, 0]], [[0, 1, 0], [0, 0, 0], [0, 1, 0]]], [[[0, 0, -1], [0, 1, 1], [0, 0, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, -1]], [[0, 0, 1], [1, 0, 1], [0, 0, 0]]], [[[0, 0, 1], [0, 0, -1], [0, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 0, -1]], [[0, 0, 0], [1, 0, 1], [0, 0, 0]]], [[[0, 0, 0], [0, 1, 1], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [-1, 0, 1]], [[0, 0, 1], [0, 0, 1], [0, 0, 0]]], [[[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, 0]]], [[[0, 0, 0], [0, 0, 1], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 1, 0], [0, 0, 0]]], [[[0, 0, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 0, 0]]], [[[0, 0, 0], [0, 0, 0], [1, 0, 0]], [[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 1, 0]]], [[[0, 0, 0], [0, 0, 0], [0, 0, 1]], [[0, 0, 0], [0, 0, 0], [0, 0, 1]], [[0, 0, 0], [0, 0, 0], [0, 0, 1]]]]

def operation_counts(triads):
    nu = [sum(1 for r in u for c in r if c) for u, v, w in triads]
    nv = [sum(1 for r in v for c in r if c) for u, v, w in triads]
    c_ef = [[sum(1 for u, v, w in triads if w[e][f]) for f in range(3)] for e in range(3)]
    add_u = sum(max(0, x - 1) for x in nu)
    add_v = sum(max(0, x - 1) for x in nv)
    add_w = sum(max(0, x - 1) for row in c_ef for x in row)
    return {"multiplications": len(triads), "additions_U": add_u,
            "additions_V": add_v, "additions_output": add_w,
            "additions_total": add_u + add_v + add_w,
            "total_scalar_ops": len(triads) + add_u + add_v + add_w,
            "U_nonzeros_total": sum(nu), "V_nonzeros_total": sum(nv),
            "W_nonzeros_total": sum(sum(1 for r in w for c in r if c) for u, v, w in triads)}


def check_random(triads, trials=20, seed=1):
    rng = random.Random(seed)
    for _ in range(trials):
        A = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
        B = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
        C = [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        D = [[0] * 3 for _ in range(3)]
        for u, v, w in triads:
            s = sum(u[i][j] * A[i][j] for i in range(3) for j in range(3))
            t = sum(v[i][j] * B[i][j] for i in range(3) for j in range(3))
            for i in range(3):
                for j in range(3):
                    D[i][j] += s * t * w[i][j]
        assert D == C
    return trials


def main():
    assert len(TRIADS) == 23
    assert all(c in (-1, 0, 1) for tr in TRIADS for m in tr for r in m for c in r)
    payload = {
        "name": "Laderman 3x3 rank 23 (Laderman 1976), via Lean formalization matrix3_triads_23",
        "m": 3, "k": 3, "n": 3,
        "U": [t[0] for t in TRIADS], "V": [t[1] for t in TRIADS], "W": [t[2] for t in TRIADS],
    }
    out = pathlib.Path(__file__).resolve().parent / "laderman23.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    counts = operation_counts(TRIADS)
    n = check_random(TRIADS)
    print(json.dumps(counts, indent=2))
    print(f"independent exact check: {n}/{n} random integer matrices match naive multiplication")
    print(f"Wrote {out}")


if __name__ == "__main__":
    main()
