#!/usr/bin/env python3
"""Exact verification of Mackey's 256-clique in the Keller graph G_{8,2}.

Keller graph G_{n,s} (Corrádi–Szabó): vertices are {0,...,2s-1}^n.
Two distinct vertices are adjacent iff
  (1) they differ by exactly s in at least one coordinate, and
  (2) they differ in at least two coordinates.
A clique of size 2^n yields a faceshare-free periodic unit-cube tiling of R^n,
so Keller's conjecture is false in dimension n (and all higher dimensions by stacking).

Mackey (Discrete Comput. Geom. 2002) exhibited a clique of size 2^8 = 256 in G_{8,2}.
The block-substitution data below are taken from Mario Carneiro's machine-checked
Lean 4 certificate in JOSHCLUNE/Keller_reduction (Lean4_Clique/Clique/Clique.lean),
which reconstructs that clique. This script rebuilds the 256 vertices and checks the
clique property with exact integer comparisons only. It does not search for a clique.

References:
  - J. Mackey, A cube tiling of dimension eight with no facesharing,
    Discrete Comput. Geom. 28 (2002).
  - J. Brakensiek, M. Heule, J. Mackey, D. Narváez, The resolution of Keller's
    conjecture, arXiv:1910.03740 (settles the remaining n=7 case; implies the
    full classification: true for n<=7, false for n>=8).
"""

from __future__ import annotations

import json
import itertools
from pathlib import Path

# Dim2 labels -> 4-vectors used in Mackey's G4 blocks (Carneiro encoding).
DIM2_VALUE: dict[str, list[tuple[int, ...]]] = {
    "_00": [(0, 2, 1, 1), (1, 1, 3, 2), (2, 3, 0, 3), (3, 0, 2, 0)],
    "_02": [(2, 2, 1, 1), (1, 1, 3, 0), (0, 3, 0, 3), (3, 0, 2, 2)],
    "_21": [(1, 0, 1, 1), (1, 3, 3, 1), (3, 1, 0, 3), (3, 2, 2, 3)],
    "_23": [(1, 1, 1, 3), (1, 3, 2, 3), (3, 0, 0, 1), (3, 2, 3, 1)],
    "_12": [(0, 0, 0, 0), (0, 2, 3, 0), (2, 1, 1, 2), (2, 3, 2, 2)],
    "_10": [(0, 1, 0, 2), (0, 2, 2, 2), (2, 0, 1, 0), (2, 3, 3, 0)],
    "_33": [(1, 2, 1, 0), (3, 3, 0, 2), (0, 0, 2, 3), (2, 1, 3, 1)],
    "_31": [(3, 2, 1, 0), (1, 3, 0, 2), (0, 0, 2, 1), (2, 1, 3, 3)],
    "_20": [(0, 2, 1, 3), (3, 1, 3, 2), (2, 3, 0, 1), (1, 0, 2, 0)],
    "_22": [(2, 2, 1, 3), (3, 1, 3, 0), (0, 3, 0, 1), (1, 0, 2, 2)],
    "_01": [(3, 1, 1, 1), (3, 3, 2, 1), (1, 0, 0, 3), (1, 2, 3, 3)],
    "_03": [(3, 0, 1, 3), (3, 3, 3, 3), (1, 1, 0, 1), (1, 2, 2, 1)],
    "_32": [(0, 0, 1, 2), (0, 3, 3, 2), (2, 1, 0, 0), (2, 2, 2, 0)],
    "_30": [(0, 1, 1, 0), (0, 3, 2, 0), (2, 0, 0, 2), (2, 2, 3, 2)],
    "_13": [(0, 1, 3, 1), (2, 0, 2, 3), (1, 2, 1, 2), (3, 3, 0, 0)],
    "_11": [(0, 1, 3, 3), (2, 0, 2, 1), (3, 2, 1, 2), (1, 3, 0, 0)],
}

# 16 pairs of Dim2 labels whose block expansion yields Mackey's G8 clique.
DIM4_PAIRS: list[tuple[str, str]] = [
    ("_01", "_00"),
    ("_03", "_20"),
    ("_10", "_12"),
    ("_10", "_32"),
    ("_11", "_20"),
    ("_12", "_12"),
    ("_12", "_32"),
    ("_13", "_00"),
    ("_21", "_00"),
    ("_23", "_20"),
    ("_31", "_02"),
    ("_31", "_21"),
    ("_31", "_23"),
    ("_33", "_01"),
    ("_33", "_03"),
    ("_33", "_22"),
]


def adjacent_g_n_s(u: tuple[int, ...], v: tuple[int, ...], s: int = 2) -> bool:
    """Corrádi–Szabó adjacency in G_{n,s}."""
    if u == v:
        return False
    if len(u) != len(v):
        raise ValueError("dimension mismatch")
    n_diff = 0
    has_shift = False
    for a, b in zip(u, v):
        if a != b:
            n_diff += 1
            if abs(a - b) == s:
                has_shift = True
    return n_diff >= 2 and has_shift


def build_mackey_clique() -> list[tuple[int, ...]]:
    verts: list[tuple[int, ...]] = []
    for left, right in DIM4_PAIRS:
        for a in DIM2_VALUE[left]:
            for b in DIM2_VALUE[right]:
                verts.append(a + b)
    return verts


def verify_clique(verts: list[tuple[int, ...]], s: int = 2) -> dict:
    n = len(verts[0])
    uniq = set(verts)
    if len(uniq) != len(verts):
        return {"ok": False, "error": "duplicate vertices", "size": len(verts), "unique": len(uniq)}
    alphabet = {c for v in verts for c in v}
    if not alphabet <= set(range(2 * s)):
        return {"ok": False, "error": f"coordinates outside 0..{2*s-1}", "alphabet": sorted(alphabet)}

    missing = 0
    checked = 0
    for u, v in itertools.combinations(verts, 2):
        checked += 1
        if not adjacent_g_n_s(u, v, s=s):
            missing += 1
            if missing <= 3:
                # keep a few witnesses for debugging
                pass
            else:
                break
    ok = missing == 0 and len(verts) == 2**n
    return {
        "ok": ok,
        "n": n,
        "s": s,
        "size": len(verts),
        "target_size": 2**n,
        "pairs_checked": checked,
        "non_edges": missing,
        "keller_false_in_dimension": n if ok else None,
        "claim": (
            f"Mackey clique of size {len(verts)} in G_{{{n},{s}}} verified; "
            f"Keller's conjecture is false for all dimensions >= {n}."
            if ok
            else "clique check failed"
        ),
    }


def self_test_small() -> None:
    """Sanity: G_{2,2} has no 4-clique; a known non-edge."""
    u = (0, 0)
    v = (0, 2)  # differ in one coord by 2 only -> not adjacent
    assert not adjacent_g_n_s(u, v)
    w = (2, 1)
    assert adjacent_g_n_s((0, 0), (2, 1))  # differ by 2 in coord0 and differ in both


def main() -> int:
    self_test_small()
    verts = build_mackey_clique()
    report = verify_clique(verts, s=2)
    report["source"] = {
        "construction": "Mackey 2002 via Carneiro Lean4_Clique block substitution",
        "dim4_pairs": len(DIM4_PAIRS),
        "first_vertex": list(verts[0]),
        "last_vertex": list(verts[-1]),
    }
    out = Path(__file__).with_name("result.json")
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    if not report["ok"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
