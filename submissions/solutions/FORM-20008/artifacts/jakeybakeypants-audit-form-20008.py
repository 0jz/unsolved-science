#!/usr/bin/env python3
"""Deterministic anti-loophole audit & queueing/security simulation for FORM-20008.

Audits Darwish et al. (2017), "The impact of the hybrid platform of internet of
things and cloud computing on healthcare systems: opportunities, challenges,
and open problems" (doi:10.1007/s12652-017-0659-1) against its catalog spec
(tier1_formal / exact_numeric_verifier, Formal Sciences > AI & ML).

Uses only Python 3.12 standard library. Run directly to reproduce all exact
closed-form queueing bounds, fixed-seed discrete-event simulations, and live
Crossref / OpenAlex / arXiv metadata checks.
"""

from __future__ import annotations

import heapq
import json
import math
import random
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1007/s12652-017-0659-1"
SEED = 20008


def fetch_json(url: str, timeout: float = 15.0) -> dict[str, Any]:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_live_metadata() -> dict[str, Any]:
    """Query Crossref, OpenAlex, and arXiv for live provenance checks."""
    out: dict[str, Any] = {}
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    out["crossref"] = {
        "title": cr.get("title", [""])[0],
        "journal": cr.get("container-title", [""])[0],
        "published_parts": cr.get("published", {}).get("date-parts", [[]])[0],
        "type": cr.get("type"),
        "is_referenced_by_count": cr.get("is-referenced-by-count"),
    }

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    out["openalex"] = {
        "id": oa.get("id"),
        "type": oa.get("type"),
        "cited_by_count": oa.get("cited_by_count"),
        "topics": [
            {
                "id": t.get("id", "").rsplit("/", 1)[-1],
                "name": t.get("display_name"),
                "subfield": t.get("subfield", {}).get("display_name"),
                "domain": t.get("domain", {}).get("display_name"),
            }
            for t in oa.get("topics", [])[:3]
        ],
    }

    query = urllib.parse.urlencode(
        {
            "search_query": 'ti:"internet of things" AND ti:"cloud" AND all:"healthcare"',
            "start": 0,
            "max_results": 3,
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
    arxiv_hits = []
    for entry in root.findall("atom:entry", ns):
        arxiv_hits.append(
            {
                "id": (entry.findtext("atom:id", "", ns) or "").strip(),
                "title": " ".join(
                    (entry.findtext("atom:title", "", ns) or "").split()
                ),
            }
        )
    out["arxiv_related"] = arxiv_hits
    return out


def mm1_exact_and_sim(
    rho: float, mu_pkt_per_s: float, prop_rtt_ms: float, n_pkts: int = 20000
) -> dict[str, float]:
    """Exact M/M/1 sojourn mean & p99 (ms) plus fixed-seed discrete-event check."""
    lam = rho * mu_pkt_per_s
    # Exact M/M/1 sojourn time is Exp(mu - lam)
    rate_ms = (mu_pkt_per_s - lam) / 1000.0
    exact_mean_q_ms = 1.0 / rate_ms
    exact_p99_q_ms = math.log(100.0) / rate_ms
    exact_mean_tot_ms = prop_rtt_ms + exact_mean_q_ms
    exact_p99_tot_ms = prop_rtt_ms + exact_p99_q_ms

    rng = random.Random(SEED + int(round(rho * 1000)))
    t_arr = 0.0
    t_free = 0.0
    sojourns_ms: list[float] = []
    for _ in range(n_pkts):
        t_arr += rng.expovariate(lam)
        svc = rng.expovariate(mu_pkt_per_s)
        start = max(t_arr, t_free)
        depart = start + svc
        t_free = depart
        sojourns_ms.append(prop_rtt_ms + (depart - t_arr) * 1000.0)
    sojourns_ms.sort()
    sim_mean = sum(sojourns_ms) / len(sojourns_ms)
    sim_p99 = sojourns_ms[int(0.99 * len(sojourns_ms)) - 1]
    return {
        "rho": rho,
        "exact_mean_ms": round(exact_mean_tot_ms, 3),
        "exact_p99_ms": round(exact_p99_tot_ms, 3),
        "sim_mean_ms": round(sim_mean, 3),
        "sim_p99_ms": round(sim_p99, 3),
    }


def mg1_priority_vs_fifo_sim(
    n_pkts: int = 40000,
    wan_bps: float = 2_000_000.0,
    lam_total: float = 54.0,
    p_crit: float = 0.05,
    crit_bytes: int = 128,
    bulk_bytes: int = 4096,
    sla_ms: float = 25.0,
) -> dict[str, Any]:
    """Compare FIFO vs non-preemptive strict priority on mixed clinical traffic.

    5% critical cardiac/ICU alerts (128 B) share a 2 Mbps WAN link with 95%
    bulk telemetry/imaging chunks (4096 B). Uses exact Pollaczek-Khinchine /
    Cobham priority queueing formulas alongside deterministic simulation.
    """
    svc_crit = (crit_bytes * 8.0) / wan_bps
    svc_bulk = (bulk_bytes * 8.0) / wan_bps
    lam1 = lam_total * p_crit
    lam2 = lam_total * (1.0 - p_crit)
    rho1 = lam1 * svc_crit
    rho2 = lam2 * svc_bulk
    rho = rho1 + rho2
    # Exact M/G/1 residual life E[R] = 0.5 * sum(lam_i * E[S_i^2]) (deterministic sizes => E[S_i^2] = s_i^2)
    res_life = 0.5 * (lam1 * (svc_crit**2) + lam2 * (svc_bulk**2))
    exact_fifo_wait_ms = (res_life / (1.0 - rho)) * 1000.0
    exact_prio_crit_wait_ms = (res_life / (1.0 - rho1)) * 1000.0
    exact_prio_bulk_wait_ms = (res_life / ((1.0 - rho1) * (1.0 - rho))) * 1000.0

    # Deterministic simulation of both policies on identical packet arrival stream
    rng = random.Random(SEED + 77)
    arrivals: list[tuple[float, int, float]] = []
    t = 0.0
    for _ in range(n_pkts):
        t += rng.expovariate(lam_total)
        is_crit = rng.random() < p_crit
        svc = svc_crit if is_crit else svc_bulk
        arrivals.append((t, 0 if is_crit else 1, svc))

    def run_policy(use_prio: bool) -> dict[str, float]:
        pq: list[tuple[int, int, float, float]] = []
        idx = 0
        now = 0.0
        crit_sojourn: list[float] = []
        all_sojourn: list[float] = []
        seq = 0
        while idx < len(arrivals) or pq:
            if not pq:
                now = max(now, arrivals[idx][0])
            while idx < len(arrivals) and arrivals[idx][0] <= now:
                t_a, cls, svc = arrivals[idx]
                key_cls = cls if use_prio else 0
                heapq.heappush(pq, (key_cls, seq, t_a, svc))
                seq += 1
                idx += 1
            _, _, t_a, svc = heapq.heappop(pq)
            start = max(now, t_a)
            depart = start + svc
            now = depart
            soj_ms = (depart - t_a) * 1000.0
            all_sojourn.append(soj_ms)
            if abs(svc - svc_crit) < 1e-12:
                crit_sojourn.append(soj_ms)
        crit_sojourn.sort()
        sla_miss = sum(1 for x in crit_sojourn if x > sla_ms) / len(crit_sojourn)
        return {
            "mean_all_ms": round(sum(all_sojourn) / len(all_sojourn), 3),
            "mean_crit_ms": round(sum(crit_sojourn) / len(crit_sojourn), 3),
            "p99_crit_ms": round(crit_sojourn[int(0.99 * len(crit_sojourn)) - 1], 3),
            "crit_sla_miss_pct": round(100.0 * sla_miss, 2),
        }

    return {
        "rho_total": round(rho, 4),
        "rho_crit": round(rho1, 4),
        "exact_fifo_wait_ms": round(exact_fifo_wait_ms, 3),
        "exact_prio_crit_wait_ms": round(exact_prio_crit_wait_ms, 3),
        "exact_prio_bulk_wait_ms": round(exact_prio_bulk_wait_ms, 3),
        "sim_fifo": run_policy(False),
        "sim_strict_priority": run_policy(True),
    }


def encryption_stability_audit() -> dict[str, Any]:
    """Show how omitting AEAD/TLS framing hides queueing instability (rho > 1)."""
    wan_bps = 2_000_000.0
    raw_bytes = 128
    aead_overhead_bytes = 32  # 12B nonce + 16B GCM tag + 4B header
    mu_raw = wan_bps / (raw_bytes * 8.0)  # 1953.125 pkt/s
    mu_enc = wan_bps / ((raw_bytes + aead_overhead_bytes) * 8.0)  # 1562.5 pkt/s
    lam_edge_load = 0.85 * mu_raw  # 1660.15625 pkt/s
    rho_raw = lam_edge_load / mu_raw
    rho_enc = lam_edge_load / mu_enc
    return {
        "mu_raw_pkt_s": mu_raw,
        "mu_enc_pkt_s": mu_enc,
        "arrival_rate_pkt_s": round(lam_edge_load, 3),
        "rho_unencrypted": round(rho_raw, 4),
        "rho_with_aead_32B": round(rho_enc, 4),
        "unstable_under_encryption": rho_enc >= 1.0,
    }


def main() -> None:
    meta = fetch_live_metadata()

    # 2 Mbps WAN bottleneck, 128 B telemetry packet => mu = 1953.125 pkt/s
    mu_wan = 2_000_000.0 / (128 * 8.0)
    cloud_sweep = [
        mm1_exact_and_sim(rho, mu_wan, prop_rtt_ms=45.0)
        for rho in (0.25, 0.50, 0.80, 0.92, 0.97)
    ]
    # Hybrid Edge/Fog filters 80% of routine frames locally => rho_wan = 0.2 * 0.97 = 0.194
    fog_at_burst = mm1_exact_and_sim(0.97 * 0.20, mu_wan, prop_rtt_ms=45.0)
    prio_vs_fifo = mg1_priority_vs_fifo_sim()
    enc_audit = encryption_stability_audit()

    report = {
        "problem_id": "FORM-20008",
        "doi": DOI,
        "live_metadata": meta,
        "cloud_only_mm1_sweep": cloud_sweep,
        "fog_80pct_filter_at_rho_0_97": fog_at_burst,
        "mg1_priority_vs_fifo": prio_vs_fifo,
        "encryption_stability_audit": enc_audit,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()