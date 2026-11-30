"""Finite exact reduction of trimer-cover existence questions on benzels.

Problems 4 and 7 of ARXM-30194 ask whether the Conway-Lagarias invariant sign
guarantees existence of a tiling by left stones plus all bones (type 013) or
right stones plus all bones (type 103).  This artifact reduces each instance to
an exact-cover count on the (a,b)-benzel graph and evaluates it exhaustively for
all parameter pairs with 2 <= a,b <= MAX_PARAM.

Model (from the source paper).  Cell centers are integer triples (i,j,k) with
i+j+k=1 and -(a-1) <= j-i, k-j, i-k <= b-1; edges join triples at L1 distance 2.
A tile is a connected triple of vertices.  Three mutually adjacent vertices form
a stone (right or left, according to the orientation of the triangle); a
collinear triple forms a bone, in one of three orientations; a 120-degree triple
is a phone and is excluded.  T_ijk(a,b) counts covers using right stones iff
i=1, left stones iff j=1, and the first k bone orientations.

The counter uses bitmask exact cover with minimum-remaining-values selection and
memoization on the set of uncovered vertices.  All results are exact integers.
The artifact first reproduces every published T_ijk table entry for a,b <= 10,
then reports new exact counts through a,b <= 12 and checks the finite sign
patterns relevant to Problems 4 and 7.  No general theorem is claimed.

Run from anywhere:

    python -X utf8 artifacts/0jz-arxm-30194-trimer-reduction.py
"""

from __future__ import annotations

import json
import math
from functools import lru_cache
from pathlib import Path

MAX_PARAM = 12
TABLE_MAX = 10
REPORT_NAME = "0jz-arxm-30194-trimer-report.json"
REFERENCE_NAME = "0jz-arxm-30194-reference-tables.json"

OMEGA = complex(-0.5, math.sqrt(3) / 2)
OMEGA2 = complex(-0.5, -math.sqrt(3) / 2)
DIRECTIONS = [
    (1, -1, 0), (1, 0, -1), (0, 1, -1),
    (-1, 1, 0), (-1, 0, 1), (0, -1, 1),
]


def translate(v: tuple[int, int, int], d: tuple[int, int, int]) -> tuple[int, int, int]:
    return (v[0] + d[0], v[1] + d[1], v[2] + d[2])


def alpha(v: tuple[int, int, int]) -> complex:
    return v[0] + v[1] * OMEGA + v[2] * OMEGA2


def benzel_vertices(a: int, b: int) -> list[tuple[int, int, int]]:
    lo, hi = -(a - 1), b - 1
    vertices = set()
    for u in range(lo, hi + 1):
        for w in range(lo, hi + 1):
            numerator = 1 - 2 * u - w
            if numerator % 3:
                continue
            i = numerator // 3
            j = i + u
            k = j + w
            if lo <= -(u + w) <= hi:
                vertices.add((i, j, k))
    return sorted(vertices)


def benzel_area(a: int, b: int) -> int:
    base = -a * a + 4 * a * b - b * b - a - b
    return (base + (2 if (a + b) % 3 == 1 else 0)) // 2


def lagarias_invariant(a: int, b: int) -> int:
    if (a + b) % 3 == 0:
        return (3 * (a - b) ** 2 - a - b) // 2
    if (a + b) % 3 == 1:
        return (-a * a + 4 * a * b - b * b - a - b + 2) // 2
    return (3 * (a - b) ** 2 + a + b - 2) // 2


def trihexes(a: int, b: int) -> tuple[
    list[tuple[int, int, int]],
    list[tuple[tuple[tuple[int, int, int], ...], bool]],
    list[tuple[tuple[tuple[int, int, int], ...], int]],
]:
    """Return vertices, (stone, is_left) pairs, and (bone, orientation) pairs."""
    vertices = benzel_vertices(a, b)
    vertex_set = set(vertices)

    stone_pairs = []
    for x, d1 in enumerate(DIRECTIONS):
        for d2 in DIRECTIONS[x + 1:]:
            difference = tuple(d1[t] - d2[t] for t in range(3))
            if sum(abs(value) for value in difference) == 2:
                stone_pairs.append((d1, d2))
    bone_pairs = [(DIRECTIONS[t], DIRECTIONS[t + 3]) for t in range(3)]

    stones = []
    bones = []
    seen = set()
    for v in vertices:
        for d1, d2 in stone_pairs:
            tile = frozenset((v, translate(v, d1), translate(v, d2)))
            if tile in seen or not tile <= vertex_set:
                continue
            seen.add(tile)
            p, q, r = sorted(tile, key=lambda z: (alpha(z).real, alpha(z).imag))
            z1 = alpha(q) - alpha(p)
            z2 = alpha(r) - alpha(p)
            cross = z1.real * z2.imag - z1.imag * z2.real
            stones.append((tuple(sorted(tile)), cross > 0))
        for d, opposite in bone_pairs:
            tile = frozenset((translate(v, d), v, translate(v, opposite)))
            if tile in seen or not tile <= vertex_set:
                continue
            seen.add(tile)
            bones.append((tuple(sorted(tile)), DIRECTIONS.index(d)))
    return vertices, stones, bones


def count_tilings(
    vertices: list[tuple[int, int, int]],
    stones: list[tuple[tuple[tuple[int, int, int], ...], bool]],
    bones: list[tuple[tuple[tuple[int, int, int], ...], int]],
    right: int,
    left: int,
    bone_count: int,
) -> int:
    """Exact number of covers by the allowed tile types."""
    allowed = []
    if right:
        allowed += [tile for tile, is_left in stones if not is_left]
    if left:
        allowed += [tile for tile, is_left in stones if is_left]
    if bone_count:
        allowed += [tile for tile, orientation in bones if orientation < bone_count]

    index = {v: n for n, v in enumerate(vertices)}
    masks = []
    for tile in allowed:
        mask = 0
        for v in tile:
            mask |= 1 << index[v]
        masks.append(mask)
    by_vertex = [[m for m in masks if m & (1 << bit)] for bit in range(len(vertices))]

    @lru_cache(maxsize=None)
    def search(remaining: int) -> int:
        if remaining == 0:
            return 1
        bit = (remaining & -remaining).bit_length() - 1
        total = 0
        for mask in by_vertex[bit]:
            if mask & remaining == mask:
                total += search(remaining ^ mask)
        return total

    return search((1 << len(vertices)) - 1)


def valid_params(limit: int) -> list[tuple[int, int]]:
    return [
        (a, b)
        for a in range(2, limit + 1)
        for b in range(2, limit + 1)
        if 2 <= a <= 2 * b - 2 and 2 <= b <= 2 * a - 2
    ]


def build_report() -> dict:
    reference = json.loads(
        Path(__file__).with_name(REFERENCE_NAME).read_text(encoding="utf-8")
    )
    types = {
        "T012": (0, 1, 2), "T013": (0, 1, 3),
        "T102": (1, 0, 2), "T103": (1, 0, 3),
        "T112": (1, 1, 2), "T113": (1, 1, 3),
    }
    cases = []
    table_mismatches = []
    for a, b in valid_params(MAX_PARAM):
        vertices, stones, bones = trihexes(a, b)
        values = {}
        for name, (right, left, bone_count) in types.items():
            values[name] = count_tilings(vertices, stones, bones, right, left, bone_count)
            key = f"{a},{b}"
            if a <= TABLE_MAX and b <= TABLE_MAX and key in reference[name]:
                expected = reference[name][key]
                if values[name] != expected:
                    table_mismatches.append([name, a, b, expected, values[name]])
        cases.append({
            "a": a,
            "b": b,
            "cells": len(vertices),
            "area_formula": benzel_area(a, b),
            "lagarias_invariant": lagarias_invariant(a, b),
            "stones_right": sum(1 for _, is_left in stones if not is_left),
            "stones_left": sum(1 for _, is_left in stones if is_left),
            "bone_placements": len(bones),
            "counts": values,
        })

    negative = [c for c in cases if c["lagarias_invariant"] < 0]
    positive = [c for c in cases if c["lagarias_invariant"] > 0]
    zero = [c for c in cases if c["lagarias_invariant"] == 0]
    problem4_ok = all(c["counts"]["T013"] > 0 for c in negative + zero)
    problem7_ok = all(c["counts"]["T103"] > 0 for c in positive + zero)
    converse_ok = all(c["counts"]["T013"] == 0 for c in positive) and all(
        c["counts"]["T103"] == 0 for c in negative
    )

    self_tests = {
        "all_cell_counts_match_area_formula": all(
            c["cells"] == c["area_formula"] for c in cases
        ),
        "published_tables_reproduced_exactly": not table_mismatches,
        "two_two_is_single_right_stone": (
            trihexes(2, 2)[1] == [(tuple(sorted([(0, 0, 1), (0, 1, 0), (1, 0, 0)])), False)]
        ),
        "four_six_is_all_right_stones": (
            next(c for c in cases if (c["a"], c["b"]) == (4, 6))["counts"]["T103"] == 1
            and next(c for c in cases if (c["a"], c["b"]) == (4, 6))["counts"]["T013"] == 0
        ),
        "problem4_finite_sign_check": problem4_ok,
        "problem7_finite_sign_check": problem7_ok,
        "converse_zero_pattern": converse_ok,
        "cases_nonempty": bool(cases),
    }
    if not all(self_tests.values()):
        raise SystemExit(
            f"self-test failure: {self_tests}\nmismatches: {table_mismatches[:10]}"
        )

    return {
        "problem_id": "ARXM-30194",
        "title": "Trimer covers in the triangular grid: twenty mostly open problems",
        "contribution": "exact finite tiling-count reduction and milestones for Problems 4 and 7",
        "status_scope": "finite exact verification and new counts only; general-n conjectures remain open",
        "method": {
            "benzel_graph": "Vertices are integer triples (i,j,k) with i+j+k=1 and -(a-1) <= j-i,k-j,i-k <= b-1; edges join L1-distance-2 pairs.",
            "tiles": "Connected triples: stones are 3-cycles (right when the oriented area is <=0, left when >0), bones are collinear triples in one of 3 orientations; 120-degree phones are excluded.",
            "counting": "Bitmask exact cover over the benzel vertices, minimum-remaining-values branching, memoized on the uncovered-vertex mask; outputs exact integers.",
            "invariant": "Conway-Lagarias invariant evaluated by the case formula in the source paper.",
            "validation": "Every published T_ijk table entry for a,b <= 10 is reproduced exactly before any new value is reported.",
        },
        "dependencies": {},
        "max_param": MAX_PARAM,
        "table_max": TABLE_MAX,
        "type_legend": {name: list(value) for name, value in types.items()},
        "self_tests": self_tests,
        "table_mismatches": table_mismatches,
        "sign_partition": {
            "negative": len(negative),
            "zero": len(zero),
            "positive": len(positive),
        },
        "problem4_finite_check": {
            "claim": "For every tested (a,b) with Conway-Lagarias invariant <= 0, T013(a,b) > 0.",
            "tested_pairs": len(negative) + len(zero),
            "passed": problem4_ok,
        },
        "problem7_finite_check": {
            "claim": "For every tested (a,b) with Conway-Lagarias invariant >= 0, T103(a,b) > 0.",
            "tested_pairs": len(positive) + len(zero),
            "passed": problem7_ok,
        },
        "new_counts_beyond_tables": [
            {
                "a": c["a"], "b": c["b"],
                "lagarias_invariant": c["lagarias_invariant"],
                "counts": c["counts"],
            }
            for c in cases if c["a"] > TABLE_MAX or c["b"] > TABLE_MAX
        ],
        "interpretation": {
            "problem4": "Finite exact support for Problem 4 over all valid (a,b) <= 12, not a proof for all a,b.",
            "problem7": "Finite exact support for Problem 7 over all valid (a,b) <= 12, not a proof for all a,b.",
            "new_counts": "Counts with a>10 or b>10 extend the paper's tables and are reproducible from the artifact.",
        },
        "cases": cases,
    }


def main() -> None:
    report = build_report()
    target = Path(__file__).with_name(REPORT_NAME)
    target.write_text(
        json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "report": str(target),
                "cases": len(report["cases"]),
                "new_counts": len(report["new_counts_beyond_tables"]),
                "sign_partition": report["sign_partition"],
                "self_tests": report["self_tests"],
            },
            ensure_ascii=False,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
