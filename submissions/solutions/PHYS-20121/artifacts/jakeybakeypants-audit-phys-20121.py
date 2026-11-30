#!/usr/bin/env python3
"""Reproducible spec-audit script for PHYS-20121 (zero external dependencies).

1. Queries Crossref and OpenAlex live for DOI 10.1109/map.2017.2686318 to
   verify the closed-access IEEE Antennas and Propagation Magazine paper
   by Fikioris, Tastsoglou, Kolezas, and Hatziafratis (2017).
2. Builds and solves (Gaussian elimination with partial pivoting) the pulse-
   basis, point-matching Method-of-Moments (MoM) system Z q = 1 for the
   reduced thin-wire electrostatic kernel K(z-z') = ((z-z')^2 + a^2)^(-1/2)
   with h=1.0, a=0.05 across N in {11, 21, 41, 81}. Demonstrates that
   residual-only grading passes violently oscillating unphysical solutions
   as N grows (Delta z < a).
"""
from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request

DOI = "10.1109/map.2017.2686318"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_metadata() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in cr.get("author", [])
    ]
    return {
        "title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published_date_parts": (
            (cr.get("published-print") or cr.get("issued") or {}).get("date-parts") or [[]]
        )[0],
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "oa_url": oa.get("open_access", {}).get("oa_url"),
    }


def solve_linear(mat: list[list[float]], rhs: list[float]) -> tuple[list[float], float]:
    n = len(rhs)
    a = [row[:] for row in mat]
    b = rhs[:]
    min_pivot = float("inf")
    for k in range(n):
        piv = max(range(k, n), key=lambda i: abs(a[i][k]))
        a[k], a[piv] = a[piv], a[k]
        b[k], b[piv] = b[piv], b[k]
        pv = a[k][k]
        min_pivot = min(min_pivot, abs(pv))
        for i in range(k + 1, n):
            factor = a[i][k] / pv
            if factor == 0.0:
                continue
            for j in range(k, n):
                a[i][j] -= factor * a[k][j]
            b[i] -= factor * b[k]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = b[i] - sum(a[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / a[i][i]
    return x, min_pivot


def mom_reduced_kernel_audit(h: float = 1.0, a_rad: float = 0.05) -> list[dict]:
    rows = []
    for n in (11, 21, 41, 81):
        dz = (2.0 * h) / n
        centers = [-h + (i + 0.5) * dz for i in range(n)]
        # Exact segment integral of 1 / sqrt((z_m - z')^2 + a^2) over [z_j - dz/2, z_j + dz/2]
        z_mat = [[0.0] * n for _ in range(n)]
        for i, zm in enumerate(centers):
            for j, zj in enumerate(centers):
                d_hi = (zj + 0.5 * dz) - zm
                d_lo = (zj - 0.5 * dz) - zm
                z_mat[i][j] = math.asinh(d_hi / a_rad) - math.asinh(d_lo / a_rad)
        rhs = [1.0] * n
        q, min_piv = solve_linear(z_mat, rhs)
        resid_inf = max(
            abs(sum(z_mat[i][j] * q[j] for j in range(n)) - rhs[i])
            for i in range(n)
        )
        max_abs_q = max(abs(qi) for qi in q)
        min_q = min(q)
        tv_q = sum(abs(q[i + 1] - q[i]) for i in range(n - 1))
        sign_flips = sum(
            1 for i in range(n - 1) if (q[i] < 0 < q[i + 1]) or (q[i] > 0 > q[i + 1])
        )
        rows.append({
            "N": n,
            "dz_over_a": round(dz / a_rad, 3),
            "min_pivot": float(f"{min_piv:.3e}"),
            "residual_Linf": float(f"{resid_inf:.3e}"),
            "min_q": round(min_q, 4),
            "max_abs_q": round(max_abs_q, 4),
            "total_variation_q": round(tv_q, 4),
            "sign_flips": sign_flips,
        })
    return rows


def main() -> None:
    meta = audit_metadata()
    print("METADATA:", json.dumps(meta, indent=2))
    print("MOM_REDUCED_KERNEL_SCAN:", json.dumps(mom_reduced_kernel_audit(), indent=2))


if __name__ == "__main__":
    main()
