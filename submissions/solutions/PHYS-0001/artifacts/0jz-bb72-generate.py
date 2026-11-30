"""Regenerate the Bravyi et al. bivariate bicycle [[72,12,6]] CSS matrices and
optionally write a PHYS-0001 verifier payload.

Construction (Nature 627, 778 (2024); arXiv:2308.07915):
  l = m = 6, A = x^3 + y + y^2, B = y^3 + x + x^2 over F2[x,y]/(x^l-1,y^m-1)
  H_X = [A | B], H_Z = [B(x^{-1},y^{-1}) | A(x^{-1},y^{-1})]

Usage:
  python artifacts/0jz-bb72-generate.py [out.json]
"""
from __future__ import annotations

import json
import sys
from pathlib import Path


def build(l: int = 6, m: int = 6):
    n_half = l * m

    def idx(i: int, j: int) -> int:
        return (i % l) * m + (j % m)

    def circulant(terms: list[tuple[int, int]]) -> list[list[int]]:
        rows: list[list[int]] = []
        for i0 in range(l):
            for j0 in range(m):
                row = [0] * n_half
                for a, b in terms:
                    row[idx(i0 + a, j0 + b)] = 1
                rows.append(row)
        return rows

    A = [(3, 0), (0, 1), (0, 2)]
    B = [(0, 3), (1, 0), (2, 0)]
    A_inv = [((-a) % l, (-b) % m) for a, b in A]
    B_inv = [((-a) % l, (-b) % m) for a, b in B]
    A_rows, B_rows = circulant(A), circulant(B)
    AT_rows, BT_rows = circulant(A_inv), circulant(B_inv)
    HX = [ar + br for ar, br in zip(A_rows, B_rows)]
    HZ = [br + ar for ar, br in zip(AT_rows, BT_rows)]
    return {
        "name": (
            "Bivariate bicycle [[72,12,6]] regenerated from Bravyi et al. "
            "polynomials: l=m=6, A=x^3+y+y^2, B=y^3+x+x^2"
        ),
        "H_X": HX,
        "H_Z": HZ,
        "max_weight_limit": 6,
        "claimed_distance": 6,
    }


def main() -> int:
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("0jz-bb72-12-6.json")
    payload = build()
    out.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
    print(f"wrote {out} n={len(payload['H_X'][0])} checks={len(payload['H_X'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
