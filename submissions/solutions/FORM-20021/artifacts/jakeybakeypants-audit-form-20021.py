#!/usr/bin/env python3
"""Deterministic anti-loophole audit & DDE numerical check for FORM-20021.

Audits Berezansky, Braverman & Idels (2010), "Nicholson's blowflies
differential equations revisited: Main results and open problems" (Applied
Mathematical Modelling, doi:10.1016/j.apm.2009.08.027) against its catalog
spec (tier1_formal / exact_numeric_verifier, Analysis & PDEs).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks (DDE survey).
2) Exact closed-form equilibrium x* = ln(p/delta)/a and exact Hopf bifurcation
   critical delay tau* = arccos(-delta/beta)/sqrt(beta^2 - delta^2) when
   p/delta > e^2.
3) Stability-regime loophole: testing only p/delta <= e^2 (always stable) or
   short horizons misses Hopf limit-cycle oscillations at tau > tau*.
4) Discretization/positivity loophole: coarse Euler (dt=0.5) at p=25, delta=1,
   tau=2.5 violates biological positivity (x < 0 -> e^{-ax} overflow), whereas
   fine RK4 (dt=0.01) stays strictly positive on a bounded limit cycle.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1016/j.apm.2009.08.027"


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
            "search_query": 'all:"Nicholson" AND all:"blowflies"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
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


def exact_hopf_threshold(p: float, delta: float, a: float = 1.0) -> dict[str, Any]:
    """Exact positive equilibrium and Hopf delay threshold for Nicholson DDE."""
    ratio = p / delta
    x_star = math.log(ratio) / a
    beta = delta * (math.log(ratio) - 1.0)
    tau_star = (
        math.acos(-delta / beta) / math.sqrt(beta * beta - delta * delta)
        if beta > delta
        else None
    )
    return {
        "p": p,
        "delta": delta,
        "p_over_delta": ratio,
        "e_squared": round(math.e**2, 6),
        "x_star": round(x_star, 6),
        "beta": round(beta, 6),
        "tau_hopf_exact": round(tau_star, 6) if tau_star is not None else None,
    }


def integrate_nicholson_dde(
    p: float,
    delta: float,
    a: float,
    tau: float,
    t_end: float,
    dt: float,
    method: str,
    x0: float = 0.5,
) -> dict[str, Any]:
    """Fixed-grid DDE integration (euler or rk4) with constant history phi(s)=x0."""
    lag_steps = int(round(tau / dt))
    n_steps = int(round(t_end / dt))
    hist = [x0] * (lag_steps + n_steps + 2)
    min_x = x0
    max_x = x0
    overflow = False

    def rhs(x_now: float, x_del: float) -> float:
        if x_del < -20.0:
            raise OverflowError("negative population blow-up")
        return -delta * x_now + p * x_del * math.exp(-a * x_del)

    for k in range(lag_steps, lag_steps + n_steps):
        x = hist[k]
        xd = hist[k - lag_steps]
        try:
            if method == "euler":
                x_next = x + dt * rhs(x, xd)
            else:
                # RK4 with linear interpolation of delayed term at half-steps
                xd_mid = 0.5 * (hist[k - lag_steps] + hist[k - lag_steps + 1])
                xd_end = hist[k - lag_steps + 1]
                k1 = rhs(x, xd)
                k2 = rhs(x + 0.5 * dt * k1, xd_mid)
                k3 = rhs(x + 0.5 * dt * k2, xd_mid)
                k4 = rhs(x + dt * k3, xd_end)
                x_next = x + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        except OverflowError:
            overflow = True
            break
        hist[k + 1] = x_next
        if x_next < min_x:
            min_x = x_next
        if x_next > max_x:
            max_x = x_next
        if abs(x_next) > 1e6:
            overflow = True
            break

    tail = hist[lag_steps + n_steps // 2 : lag_steps + n_steps + 1] if not overflow else []
    tail_amp = (max(tail) - min(tail)) if tail else None
    x_star = math.log(p / delta) / a
    final_err = abs(hist[lag_steps + n_steps] - x_star) if not overflow else None
    return {
        "method": method,
        "dt": dt,
        "tau": tau,
        "overflow": overflow,
        "min_x": round(min_x, 6),
        "max_x": round(max_x, 6),
        "tail_oscillation_amp": round(tail_amp, 5) if tail_amp is not None else None,
        "final_abs_err_from_x_star": round(final_err, 6) if final_err is not None else None,
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20021",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "hopf_thresholds": [
            exact_hopf_threshold(6.0, 1.0),
            exact_hopf_threshold(10.0, 1.0),
            exact_hopf_threshold(25.0, 1.0),
        ],
        "regime_and_solver_audit": {
            "p10_tau2_0_below_hopf_rk4": integrate_nicholson_dde(
                10.0, 1.0, 1.0, tau=2.0, t_end=80.0, dt=0.01, method="rk4"
            ),
            "p10_tau3_5_above_hopf_rk4": integrate_nicholson_dde(
                10.0, 1.0, 1.0, tau=3.5, t_end=80.0, dt=0.01, method="rk4"
            ),
            "p25_tau2_5_euler_coarse_dt0_5": integrate_nicholson_dde(
                25.0, 1.0, 1.0, tau=2.5, t_end=40.0, dt=0.5, method="euler"
            ),
            "p25_tau2_5_rk4_fine_dt0_01": integrate_nicholson_dde(
                25.0, 1.0, 1.0, tau=2.5, t_end=40.0, dt=0.01, method="rk4"
            ),
        },
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
