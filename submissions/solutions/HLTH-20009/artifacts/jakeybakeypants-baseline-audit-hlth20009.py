#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API + dynamical-systems baseline audit for HLTH-20009:
"Open problems in some competition models"
(Journal of Difference Equations and Applications, 2011;
 DOI: 10.1080/10236198.2011.559468)

Queries live public APIs:
  1. Crossref REST API: verifies the primary paper is published in the pure/applied
     mathematics journal 'Journal of Difference Equations and Applications' (not
     Public Health & Epidemiology).
  2. OpenAlex REST API: retrieves primary topics/concepts for the DOI to document
     the taxonomic misfiling under 'Epidemiologic Methods & Study Design'.
  3. Deterministic discrete-time competition-map audit (Leslie-Gower & Ricker):
     demonstrates why the problem card's 'tier2_simulation / docker_benchmark'
     ("beating the public baseline") cannot certify global asymptotic stability (GAS)
     or competitive exclusion—exposing both (a) separatrix/basin-of-attraction
     sensitivity and (b) near-bifurcation slow-transient misclassification.

Produces: jakeybakeypants-baseline-results-hlth20009.json
"""

from __future__ import annotations

import json
import math
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (HLTH-20009; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25


def http_json(url: str) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=TIMEOUT_SEC) as resp:
        raw = resp.read().decode("utf-8").strip()
        return json.loads(raw) if raw else {}


def query_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    payload = http_json(url)
    msg = payload["message"]
    title = (msg.get("title") or [""])[0]
    journal = (msg.get("container-title") or [""])[0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:5]
    ]
    year = None
    for key in ("published-print", "published-online", "issued", "created"):
        parts = (msg.get(key) or {}).get("date-parts")
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "doi": doi,
        "title": title,
        "journal": journal,
        "year": year,
        "authors_first5": authors,
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
        "type": msg.get("type"),
    }


def query_openalex(doi: str) -> dict[str, Any]:
    url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='/')}"
    w = http_json(url)
    primary_topic = w.get("primary_topic") or {}
    concepts = [
        {"name": c.get("display_name"), "score": round(float(c.get("score", 0.0)), 4)}
        for c in (w.get("concepts") or [])[:6]
    ]
    return {
        "openalex_id": w.get("id"),
        "cited_by_count": w.get("cited_by_count"),
        "primary_topic": {
            "name": primary_topic.get("display_name"),
            "subfield": (primary_topic.get("subfield") or {}).get("display_name"),
            "field": (primary_topic.get("field") or {}).get("display_name"),
            "domain": (primary_topic.get("domain") or {}).get("display_name"),
        },
        "top_concepts": concepts,
    }


def iterate_leslie_gower(x0: float, y0: float, b1: float, b2: float, c1: float, c2: float, steps: int) -> tuple[float, float]:
    x, y = x0, y0
    for _ in range(steps):
        xn = (b1 * x) / (1.0 + x + c1 * y)
        yn = (b2 * y) / (1.0 + c2 * x + y)
        x, y = xn, yn
    return x, y


def iterate_ricker_competition(x0: float, y0: float, r1: float, r2: float, a12: float, a21: float, steps: int) -> list[tuple[float, float]]:
    x, y = x0, y0
    tail = []
    for i in range(steps):
        xn = x * math.exp(r1 - x - a12 * y)
        yn = y * math.exp(r2 - a21 * x - y)
        x, y = xn, yn
        if i >= steps - 16:
            tail.append((round(x, 5), round(y, 5)))
    return tail


def dynamical_systems_loophole_audit() -> dict[str, Any]:
    # 1. Bistable Leslie-Gower separatrix loophole:
    # b1=3.0, b2=3.0, c1=1.5, c2=1.5 -> K1=2, K2=2; interior saddle at (0.8, 0.8), separatrix x=y.
    b1, b2, c1, c2 = 3.0, 3.0, 1.5, 1.5
    p1 = iterate_leslie_gower(0.81, 0.79, b1, b2, c1, c2, 500)
    p2 = iterate_leslie_gower(0.79, 0.81, b1, b2, c1, c2, 500)

    # 2. Near-bifurcation slow-transient loophole:
    # b1=3.0, b2=3.0, c1=0.99, c2=1.005 -> K1=2, K2=2; species 1 globally wins (x->2, y->0),
    # yet after 500 steps y is still visibly nonzero, fooling short-horizon simulation.
    t500 = iterate_leslie_gower(0.5, 1.5, 3.0, 3.0, 0.99, 1.005, 500)
    t5000 = iterate_leslie_gower(0.5, 1.5, 3.0, 3.0, 0.99, 1.005, 5000)

    # 3. Ricker competition non-monotone / chaotic coexistence regime:
    # r1=2.8, r2=2.8, a12=0.4, a21=0.4 -> positive interior attractor is non-equilibrium (oscillatory/chaotic).
    ricker_tail = iterate_ricker_competition(1.1, 0.9, 2.8, 2.8, 0.4, 0.4, 2000)
    xs = [pt[0] for pt in ricker_tail]
    ys = [pt[1] for pt in ricker_tail]

    return {
        "bistable_separatrix_sensitivity": {
            "params": {"b1": b1, "b2": b2, "c1": c1, "c2": c2},
            "ic_above_separatrix": [0.81, 0.79],
            "state_t500_above": [round(p1[0], 6), round(p1[1], 6)],
            "ic_below_separatrix": [0.79, 0.81],
            "state_t500_below": [round(p2[0], 6), round(p2[1], 6)],
            "insight": "A 0.02 perturbation across the invariant saddle manifold flips exclusion from species 2 to species 1; finite-grid simulation cannot certify global basins.",
        },
        "near_bifurcation_slow_transient": {
            "params": {"b1": 3.0, "b2": 3.0, "c1": 0.99, "c2": 1.005},
            "ic": [0.5, 1.5],
            "state_t500": [round(t500[0], 6), round(t500[1], 6)],
            "state_t5000": [round(t5000[0], 6), round(t5000[1], 6)],
            "insight": "Species 2 is still >0.1 at t=500 despite asymptotic extinction (y->0), proving finite-horizon simulation misclassifies coexistence vs. exclusion.",
        },
        "ricker_non_equilibrium_oscillation": {
            "params": {"r1": 2.8, "r2": 2.8, "a12": 0.4, "a21": 0.4},
            "tail_x_min_max": [min(xs), max(xs)],
            "tail_y_min_max": [min(ys), max(ys)],
            "insight": "Non-monotone Ricker competition exhibits large-amplitude non-equilibrium oscillations/chaos where fixed-point local linearization fails to predict global permanence.",
        },
    }


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20009.json"

    doi = "10.1080/10236198.2011.559468"
    crossref_meta = query_crossref(doi)
    time.sleep(0.2)
    openalex_meta = query_openalex(doi)
    dyn_audit = dynamical_systems_loophole_audit()

    result = {
        "problem_id": "HLTH-20009",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": crossref_meta,
        "literature_openalex": openalex_meta,
        "dynamical_systems_loophole_audit": dyn_audit,
        "key_loophole_findings": {
            "domain_misclassification": (
                f"HLTH-20009 cites '{crossref_meta['title']}' in '{crossref_meta['journal']}' "
                f"({crossref_meta['year']}, {crossref_meta['is_referenced_by_count']} Crossref cites)—a "
                "discrete-time mathematical dynamical-systems paper—yet was misfiled under "
                "'Health Sciences > Public Health & Epidemiology > Epidemiologic Methods & Study Design'."
            ),
            "tier2_simulation_cannot_prove_global_stability": (
                "The problem card assigns tier2_simulation / docker_benchmark ('objectively beating the "
                "public baseline') with placeholder verifier 'verifiers/pending/hlth-20009', but open "
                "problems in discrete competition models ask for universal analytical theorems (global "
                "asymptotic stability, permanence, competitive exclusion, and basin boundaries across "
                "entire parameter domains), which finite-seed simulation can neither prove nor falsify "
                "near separatrices or slow-transient bifurcations."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "journal": crossref_meta["journal"],
        "authors": crossref_meta["authors_first5"],
        "crossref_cites": crossref_meta["is_referenced_by_count"],
        "openalex_primary_topic": openalex_meta["primary_topic"],
        "slow_transient_t500_y": dyn_audit["near_bifurcation_slow_transient"]["state_t500"][1],
        "slow_transient_t5000_y": dyn_audit["near_bifurcation_slow_transient"]["state_t5000"][1],
    }, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
