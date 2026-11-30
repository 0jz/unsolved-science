#!/usr/bin/env python3
"""
MATH-10197: face-neighbourly polyhedron with more than seven faces.

Setting: a closed orientable polyhedral surface with n faces, every two faces
sharing EXACTLY ONE edge (the catalog's condition; the 2026 eight-face examples
of Mizhaev and Rost-Vigh have 8 pairs sharing TWO collinear edges, so they do
not satisfy it).

Exact consequences, all integer arithmetic:

  (1) A face cannot share two edges with the same partner, so each face has
      exactly n-1 edges: sum of face sizes = n(n-1) and E = C(n,2).
  (2) Euler: V - E + n = 2 - 2g  =>  V = 2 - 2g + C(n,2) - n.
  (3) Every vertex has valence >= 3 (a genuine polyhedron), so 3V <= 2E = n(n-1).
  (4) If every vertex is trivalent, 3V = 2E and (2)-(3) give
          g = (n-3)(n-4)/12,
      an integer only for n = 0,3,4,7 (mod 12).

Consequences for the open question: n = 8, 9, 10, 11 admit NO trivalent example
(5/3, 5/2, 7/2, 14/3 are not integers), so any 8..11-face example must have a
vertex of valence >= 4, and (3) forces g >= 2 for n = 8. The next trivalent case
is n = 12 (g = 6), the classical candidate dual to a neighbourly 12-vertex
triangulation of genus 6.

This script verifies (1)-(4) and enumerates the admissible valence sequences.
It does not construct or exclude any surface: it isolates the remaining gap.
"""
from __future__ import annotations

import json
from math import comb


def partitions_into(total: int, parts: int, lo: int, hi: int):
    """All multisets of `parts` integers in [lo, hi] summing to `total`."""
    if parts == 0:
        if total == 0:
            yield ()
        return
    if total < parts * lo or total > parts * hi:
        return
    for first in range(lo, min(hi, total - (parts - 1) * lo) + 1):
        for rest in partitions_into(total - first, parts - 1, first, hi):
            yield (first,) + rest


def analyse(n: int, max_g: int = 12) -> dict:
    E = comb(n, 2)          # (1)
    two_E = 2 * E
    rows = []
    for g in range(0, max_g + 1):
        V = 2 - 2 * g + E - n      # (2)
        if V < 3:
            continue
        if 3 * V > two_E:          # (3)
            continue
        trivalent = (3 * V == two_E)
        seqs = []
        cap = 10**9 if n <= 9 else 3   # small cases are listed in full
        for seq in partitions_into(two_E, V, 3, n - 1):
            seqs.append(seq)
            if len(seqs) >= cap:
                break
        rows.append({"genus": g, "V": V, "trivalent": trivalent,
                     "example_valence_sequences": seqs,
                     "n_sequences_listed": len(seqs),
                     "n_sequences_complete": len(seqs) < cap})
        # (4) trivalent requires g = (n-3)(n-4)/12 exactly
        if trivalent:
            num = (n - 3) * (n - 4)
            assert 12 * g == num, (n, g, num)
    return {
        "n_faces": n,
        "edges": E,
        "vertices_formula": "V = 2 - 2g + C(n,2) - n",
        "trivalent_genus": (f"{(n - 3) * (n - 4)}/12" if (n - 3) * (n - 4) % 12
                            else (n - 3) * (n - 4) // 12),
        "trivalent_possible": (n - 3) * (n - 4) % 12 == 0,
        "admissible": rows,
    }


def main() -> dict:
    out = {"problem": "MATH-10197",
           "condition": "n faces, every pair of faces shares exactly one edge",
           "table": [analyse(n) for n in range(3, 15)]}
    # known examples as consistency checks
    checks = {
        "tetrahedron": {"n": 4, "E": 6, "V": 4, "g": 0, "trivalent": True},
        "szilassi": {"n": 7, "E": 21, "V": 14, "g": 1, "trivalent": True},
        "next_trivalent_candidate": {"n": 12, "E": 66, "V": 44, "g": 6,
                                     "trivalent": True},
    }
    for name, c in checks.items():
        V = 2 - 2 * c["g"] + comb(c["n"], 2) - c["n"]
        assert V == c["V"], (name, V, c["V"])
        assert comb(c["n"], 2) == c["E"], name
        assert 3 * V == 2 * c["E"], name
        assert 12 * c["g"] == (c["n"] - 3) * (c["n"] - 4), name
    out["known_example_checks"] = checks
    out["conclusions"] = {
        "no_trivalent_example_for": [n for n in range(5, 12)
                                     if (n - 3) * (n - 4) % 12],
        "eight_faces_requires": "genus >= 2 and at least one vertex of valence >= 4",
        "next_trivalent_case": 12,
    }
    print(json.dumps(out, indent=1))
    return out


if __name__ == "__main__":
    main()
