#!/usr/bin/env python3
"""Deterministic anti-loophole audit & Filippov/grazing PWS check for FORM-20039.

Audits Colombo, di Bernardo, Hogan & Jeffrey (2012), "Bifurcations of
piecewise smooth flows: Perspectives, methodologies and open problems"
(Physica D, doi:10.1016/j.physd.2011.09.017) against its catalog spec
(tier1_formal / exact_numeric_verifier, Dynamical Systems).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Filippov sliding flow on Sigma={x=0}: exact sliding dynamics dy/dt=-1.5*y
   (y(t)=y0*exp(-1.5*t), x(t)=0) vs fixed-step RK4 across dt={0.1,0.05,0.025}
   degrading from O(dt^4) to O(dt^1) with O(dt) chattering, and tanh(x/eps)
   regularization shifting trajectories by O(eps).
3) Nordmark square-root grazing map: linear stability on x<=0 (slope -0.5)
   misses infinite-derivative instability at x=0+ when mu crosses 0.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1016/j.physd.2011.09.017"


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
            "search_query": 'all:"piecewise smooth" AND all:"Filippov" AND all:"bifurcation"',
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


def rk4_filippov(dt: float, t_end: float = 2.0, eps: float | None = None) -> dict[str, Any]:
    """Integrate 2D Filippov sliding flow from (x0=0.0, y0=0.8) with RK4."""
    x, y = 0.0, 0.8
    n = int(round(t_end / dt))
    max_abs_x = 0.0

    def rhs(xv: float, yv: float) -> tuple[float, float]:
        if eps is None:
            s = 1.0 if xv > 0.0 else (-1.0 if xv < 0.0 else 0.0)
        else:
            s = math.tanh(xv / eps)
        # F+: (-1-y, 1-0.5y) for s=+1; F-: (+1-y, -1-0.5y) for s=-1
        return (-s - yv, s - 0.5 * yv)

    for _ in range(n):
        k1x, k1y = rhs(x, y)
        k2x, k2y = rhs(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y)
        k3x, k3y = rhs(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y)
        k4x, k4y = rhs(x + dt * k3x, y + dt * k3y)
        x += (dt / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
        y += (dt / 6.0) * (k1y + 2 * k2y + 2 * k3y + k4y)
        if abs(x) > max_abs_x:
            max_abs_x = abs(x)

    # Exact Filippov sliding solution: x(t) = 0, y(t) = 0.8 * exp(-1.5 * t)
    y_exact = 0.8 * math.exp(-1.5 * t_end)
    return {
        "dt": dt,
        "regularization_eps": eps,
        "y_exact": round(y_exact, 6),
        "y_num": round(y, 6),
        "y_abs_err": float(f"{abs(y - y_exact):.3e}"),
        "max_chatter_abs_x": float(f"{max_abs_x:.3e}"),
    }


def filippov_and_nordmark_audit() -> dict[str, Any]:
    rk_runs = [rk4_filippov(dt) for dt in (0.1, 0.05, 0.025)]
    # Empirical RK4 order on discontinuous Filippov system (drops from 4 to ~1)
    e0 = rk_runs[0]["y_abs_err"]
    e1 = rk_runs[1]["y_abs_err"]
    e2 = rk_runs[2]["y_abs_err"]
    reg_run = rk4_filippov(dt=0.01, eps=0.1)

    # Nordmark square-root grazing map:
    # x_{n+1} = mu - 0.5*x_n (x_n <= 0), else mu - 1.8*sqrt(x_n) (x_n > 0)
    def run_nordmark(mu: float, steps: int = 200) -> dict[str, Any]:
        x = -0.02
        tail = []
        for i in range(steps):
            x = (mu - 0.5 * x) if x <= 0.0 else (mu - 1.8 * math.sqrt(x))
            if i >= steps - 40:
                tail.append(x)
        return {
            "mu": mu,
            "smooth_left_eigenvalue": -0.5,
            "tail_min_x": round(min(tail), 5),
            "tail_max_x": round(max(tail), 5),
            "tail_spread": round(max(tail) - min(tail), 5),
        }

    return {
        "filippov_rk4_discontinuous_runs": rk_runs,
        "filippov_rk4_empirical_orders": [
            round(math.log2(e0 / e1), 3),
            round(math.log2(e1 / e2), 3),
        ],
        "tanh_regularized_dt0_01_eps0_1": reg_run,
        "nordmark_grazing_map": {
            "pre_grazing_mu_minus0_05": run_nordmark(-0.05),
            "post_grazing_mu_plus0_05": run_nordmark(0.05),
        },
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20039",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "filippov_and_nordmark_audit": filippov_and_nordmark_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()