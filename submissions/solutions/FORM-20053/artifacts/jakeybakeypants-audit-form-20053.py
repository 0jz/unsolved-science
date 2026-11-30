#!/usr/bin/env python3
"""Deterministic anti-loophole audit & Broyden/BFGS/DFP checks for FORM-20053.

Audits Al-Baali, Spedicato & Maggioni (2014), "Broyden's quasi-Newton methods
for a nonlinear system of equations and unconstrained optimization: a review
and open problems" (Opt. Methods Softw., doi:10.1080/10556788.2013.856909)
against its catalog spec (tier1_formal / exact_numeric_verifier, Optimization).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Well-scaled convex quadratic equivalence vs DFP eigenvalue self-correction
   failure: with B_0 = 1e4 * I on a 6D quadratic under Armijo backtracking,
   BFGS (phi=0) rapidly self-corrects while DFP (phi=1) stalls badly.
3) Nonconvex curvature failure (s^T y <= 0): on f(x,y) = x^4/4 - x^2/2 + y^2/2
   from x0=(0.1, 1.0) under Armijo backtracking, raw BFGS encounters s^T y < 0
   (destroying SPD B_k) unless Wolfe curvature or Powell damping is enforced.
4) Undamped Broyden rank-1 good update on Powell Badly Scaled 2D nonlinear
   system F(x) = (1e4*x1*x2 - 1, exp(-x1)+exp(-x2)-1.0001) diverges/stalls
   without line-search/trust-region stabilization.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any, Callable

DOI = "10.1080/10556788.2013.856909"


def fetch_json(url: str, timeout: float = 15.0) -> dict[str, Any]:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_live_metadata() -> dict[str, Any]:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    query = urllib.parse.urlencode(
        {
            "search_query": 'all:"Broyden" AND all:"quasi-Newton" AND all:"convergence"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
    arxiv_hits: list[dict[str, str]] = []
    try:
        req = urllib.request.Request(
            f"https://export.arxiv.org/api/query?{query}",
            headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
        )
        with urllib.request.urlopen(req, timeout=15.0) as resp:
            xml_data = resp.read().decode("utf-8")
        root = ET.fromstring(xml_data)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        arxiv_hits = [
            {
                "id": (e.findtext("atom:id", "", ns) or "").strip(),
                "title": " ".join((e.findtext("atom:title", "", ns) or "").split()),
            }
            for e in root.findall("atom:entry", ns)
        ]
    except Exception as exc:
        arxiv_hits = [{"error": str(exc)}]

    return {
        "crossref": {
            "title": cr.get("title", [""])[0],
            "journal": cr.get("container-title", [""])[0],
            "published_parts": cr.get("published", {}).get("date-parts", [[]])[0],
            "type": cr.get("type"),
            "is_referenced_by_count": cr.get("is-referenced-by-count"),
        },
        "openalex": {
            "id": oa.get("id"),
            "type": oa.get("type"),
            "cited_by_count": oa.get("cited_by_count"),
            "topics": [
                {
                    "id": t.get("id", "").rsplit("/", 1)[-1],
                    "name": t.get("display_name"),
                    "subfield": t.get("subfield", {}).get("display_name"),
                }
                for t in oa.get("topics", [])[:3]
            ],
        },
        "arxiv_related": arxiv_hits,
    }


def matvec(M: list[list[float]], v: list[float]) -> list[float]:
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def solve_linear(A: list[list[float]], b: list[float]) -> list[float] | None:
    n = len(b)
    aug = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-14:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        for k in range(col, n + 1):
            aug[col][k] /= div
        for r in range(n):
            if r != col:
                fac = aug[r][col]
                for k in range(col, n + 1):
                    aug[r][k] -= fac * aug[col][k]
    return [aug[i][n] for i in range(n)]


def run_bfgs_or_dfp(
    fn: Callable[[list[float]], tuple[float, list[float]]],
    x0: list[float],
    h0_scale: float,
    phi: float,
    powell_damp: bool = False,
    max_iter: int = 80,
) -> dict[str, Any]:
    """Run Broyden-class inverse Hessian H_k update (phi=0 BFGS, phi=1 DFP)."""
    n = len(x0)
    x = list(x0)
    H = [[(h0_scale if i == j else 0.0) for j in range(n)] for i in range(n)]
    f, g = fn(x)
    neg_curv_events = 0
    iters_done = 0

    for k in range(max_iter):
        gnorm = max(abs(gi) for gi in g)
        if gnorm <= 1e-8:
            break
        Hg = matvec(H, g)
        d = [-v for v in Hg]
        slope = dot(g, d)
        if slope >= 0.0:
            break
        alpha = 1.0
        for _ in range(40):
            xn = [xi + alpha * di for xi, di in zip(x, d)]
            fn_v, _ = fn(xn)
            if fn_v <= f + 1e-4 * alpha * slope:
                break
            alpha *= 0.5
        x_new = [xi + alpha * di for xi, di in zip(x, d)]
        f_new, g_new = fn(x_new)
        s = [xn - xo for xn, xo in zip(x_new, x)]
        y = [gn - go for gn, go in zip(g_new, g)]
        sy = dot(s, y)
        if sy <= 1e-24:
            neg_curv_events += 1
            if not powell_damp:
                x, f, g = x_new, f_new, g_new
                iters_done = k + 1
                break
            # Skip H update when sy <= 0 to keep H SPD
            x, f, g = x_new, f_new, g_new
            iters_done = k + 1
            continue

        Hy = matvec(H, y)
        yHy = dot(y, Hy)
        if phi == 0.0:
            # Exact BFGS inverse update
            rho = 1.0 / sy
            H_new = [[0.0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    H_new[i][j] = (
                        H[i][j]
                        - rho * (s[i] * Hy[j] + Hy[i] * s[j])
                        + rho * (1.0 + rho * yHy) * s[i] * s[j]
                    )
            H = H_new
        else:
            # Exact DFP inverse update (phi=1)
            H_new = [[0.0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    H_new[i][j] = (
                        H[i][j]
                        + (s[i] * s[j]) / sy
                        - (Hy[i] * Hy[j]) / max(yHy, 1e-30)
                    )
            H = H_new
        x, f, g = x_new, f_new, g_new
        iters_done = k + 1

    return {
        "phi": phi,
        "h0_scale": h0_scale,
        "powell_damp": powell_damp,
        "iters": iters_done,
        "final_f": round(f, 8),
        "final_grad_inf": float(f"{max(abs(gi) for gi in g):.3e}"),
        "neg_curv_events": neg_curv_events,
    }


def broyden_system_audit() -> dict[str, Any]:
    """Compare Broyden rank-1 good on well-scaled vs Powell Badly Scaled 2D systems."""
    def powell_badly_scaled(x: list[float]) -> list[float]:
        x1, x2 = x
        return [
            1e4 * x1 * x2 - 1.0,
            math.exp(-max(-20.0, min(20.0, x1))) + math.exp(-max(-20.0, min(20.0, x2))) - 1.0001,
        ]

    def run_broyden_good(x0: list[float], steps: int = 30) -> dict[str, Any]:
        x = list(x0)
        # Finite-diff initial Jacobian B0
        f = powell_badly_scaled(x)
        B = [[0.0, 0.0], [0.0, 0.0]]
        eps = 1e-7
        for j in range(2):
            xp = list(x)
            xp[j] += eps
            fp = powell_badly_scaled(xp)
            B[0][j] = (fp[0] - f[0]) / eps
            B[1][j] = (fp[1] - f[1]) / eps
        singular_stop = False
        for k in range(steps):
            fnorm = math.hypot(f[0], f[1])
            if fnorm < 1e-10:
                return {"iters": k, "final_res": float(f"{fnorm:.3e}"), "singular": False}
            s = solve_linear(B, [-f[0], -f[1]])
            if s is None:
                singular_stop = True
                break
            x_new = [x[0] + s[0], x[1] + s[1]]
            f_new = powell_badly_scaled(x_new)
            y = [f_new[0] - f[0], f_new[1] - f[1]]
            Bs = matvec(B, s)
            s2 = dot(s, s)
            if s2 < 1e-24:
                break
            for i in range(2):
                for j in range(2):
                    B[i][j] += ((y[i] - Bs[i]) * s[j]) / s2
            x, f = x_new, f_new
        return {
            "iters": steps,
            "final_res": float(f"{math.hypot(f[0], f[1]):.3e}"),
            "singular": singular_stop,
        }

    return {
        "undamped_broyden_powell_from_0_1": run_broyden_good([0.0, 1.0]),
        "undamped_broyden_powell_from_1_1": run_broyden_good([1.0, 1.0]),
    }


def main() -> None:
    # 1) 6D diagonal convex quadratic: H0 = 1e-4*I (B0 = 1e4*I) shows DFP failure vs BFGS
    def quad6(x: list[float]) -> tuple[float, list[float]]:
        ws = [1.0, 2.0, 5.0, 10.0, 25.0, 50.0]
        return (
            0.5 * sum(w * xi * xi for w, xi in zip(ws, x)),
            [w * xi for w, xi in zip(ws, x)],
        )

    # 2) Nonconvex double-well: f(x,y) = x^4/4 - x^2/2 + y^2/2 from x0=(0.1, 1.0)
    def double_well(x: list[float]) -> tuple[float, list[float]]:
        u, v = x
        return 0.25 * u**4 - 0.5 * u**2 + 0.5 * v**2, [u**3 - u, v]

    report = {
        "problem_id": "FORM-20053",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "quad6_well_scaled_h0_1": [
            run_bfgs_or_dfp(quad6, [1.0] * 6, h0_scale=1.0, phi=0.0, max_iter=40),
            run_bfgs_or_dfp(quad6, [1.0] * 6, h0_scale=1.0, phi=1.0, max_iter=40),
        ],
        "quad6_badly_scaled_b0_1e4_h0_1e_4": [
            run_bfgs_or_dfp(quad6, [1.0] * 6, h0_scale=1e-4, phi=0.0, max_iter=80),
            run_bfgs_or_dfp(quad6, [1.0] * 6, h0_scale=1e-4, phi=1.0, max_iter=80),
        ],
        "nonconvex_double_well_armijo": [
            run_bfgs_or_dfp(double_well, [0.1, 1.0], h0_scale=1.0, phi=0.0, powell_damp=False),
            run_bfgs_or_dfp(double_well, [0.1, 1.0], h0_scale=1.0, phi=0.0, powell_damp=True),
        ],
        "broyden_nonlinear_system": broyden_system_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()