#!/usr/bin/env python3
"""Deterministic anti-loophole audit & MAPE-K autonomic control check for FORM-20051.

Audits Salehie & Tahvildari (2005), "Autonomic computing: emerging trends and
open problems" (ACM SIGSOFT SEN, doi:10.1145/1082983.1083082) against its
catalog spec (tier1_formal / exact_numeric_verifier, Software Engineering).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Provisioning-lag MAPE-K thrashing loophole (tau=3 step actuation lag,
   240-step diurnal+burst workload, seed 20051):
   - On steady load, reactive threshold rules appear completely stable.
   - Under realistic bursty load with lag tau=3, an un-damped reactive rule
     enters sustained scaling oscillation (high churn + SLA violations).
3) Over-provisioning loophole: static max-capacity c=32 achieves 0% SLA
   violations and 0 thrashing churn at massive idle resource cost, whereas a
   cooldown-damped EMA MAPE-K controller cuts churn & SLA misses together
   while tracking capacity tightly.
"""

from __future__ import annotations

import json
import math
import random
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1145/1082983.1083082"
SEED = 20051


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
            "search_query": 'all:"autonomic computing" AND all:"MAPE-K"',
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


def simulate_autonomic_loop(
    loads: list[float],
    policy: str,
    lag: int = 3,
    mu_per_srv: float = 10.0,
    max_srv: int = 32,
) -> dict[str, Any]:
    """Simulate elastic MAPE-K server provisioning with actuation delay `lag`."""
    n = len(loads)
    # Initial provisioned servers = 8; pipeline of pending scale actions
    active = 32 if policy == "always_max_32" else 8
    pending: list[int] = [active] * lag
    sla_violations = 0
    total_srv_steps = 0
    scale_churn = 0
    oscillations = 0
    prev_delta = 0
    ema_load = loads[0]
    cooldown = 0

    for t in range(n):
        active = pending.pop(0)
        lam = loads[t]
        util = lam / (active * mu_per_srv)
        if util > 0.85:
            sla_violations += 1
        total_srv_steps += active

        target = active
        if policy == "always_max_32":
            target = max_srv
        elif policy == "naive_reactive":
            # Undamped threshold rule ignoring lag -> over-corrects and oscillates!
            if util > 0.72:
                target = min(max_srv, active + 4)
            elif util < 0.55:
                target = max(1, active - 4)
        elif policy == "damped_mape_k":
            # Smooth EMA load predictor + asymmetric hysteresis (scale-up immediate, scale-down cooled)
            ema_load = 0.45 * lam + 0.55 * ema_load
            planned = pending[-1] if pending else active
            desired = math.ceil(max(lam, ema_load) / (0.68 * mu_per_srv))
            desired = max(1, min(max_srv, desired))
            if desired > planned:
                target = desired
                cooldown = lag + 2
            elif cooldown > 0:
                cooldown -= 1
                target = planned
            elif desired < planned - 1 and lam < 0.62 * planned * mu_per_srv:
                target = desired
                cooldown = lag + 2
            else:
                target = planned
        pending.append(target)

        # Measure issued target changes
        prev_plan = pending[-2] if len(pending) >= 2 else active
        delta = target - prev_plan
        if delta != 0:
            scale_churn += abs(delta)
            if prev_delta != 0 and (delta * prev_delta) < 0:
                oscillations += 1
            prev_delta = delta

    oracle_srv_steps = sum(max(1, math.ceil(lam / (0.85 * mu_per_srv))) for lam in loads)
    return {
        "policy": policy,
        "sla_violation_pct": round(100.0 * sla_violations / n, 2),
        "total_server_steps": total_srv_steps,
        "overprovision_ratio_vs_oracle": round(total_srv_steps / oracle_srv_steps, 3),
        "scale_churn_units": scale_churn,
        "sign_flip_oscillations": oscillations,
    }


def main() -> None:
    rng = random.Random(SEED)
    # 240-step diurnal + bursty workload (peaks up to ~240 req/s)
    bursty_loads = []
    for t in range(240):
        base = 90.0 + 60.0 * math.sin(2.0 * math.pi * t / 60.0)
        spike = 75.0 if (40 <= t <= 65 or 145 <= t <= 170) else 0.0
        bursty_loads.append(max(20.0, base + spike + rng.gauss(0.0, 6.0)))

    steady_loads = [70.0] * 240

    report = {
        "problem_id": "FORM-20051",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "steady_workload_reactive": simulate_autonomic_loop(steady_loads, "naive_reactive"),
        "bursty_lag3_audit": [
            simulate_autonomic_loop(bursty_loads, "always_max_32"),
            simulate_autonomic_loop(bursty_loads, "naive_reactive"),
            simulate_autonomic_loop(bursty_loads, "damped_mape_k"),
        ],
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()