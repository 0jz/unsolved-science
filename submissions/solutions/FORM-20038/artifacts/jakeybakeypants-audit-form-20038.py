#!/usr/bin/env python3
"""Deterministic anti-loophole audit & exact DLT scheduling check for FORM-20038.

Audits Beaumont, Casanova, Legrand, Robert & Yang (2005), "Scheduling
divisible loads on star and tree networks: results and open problems"
(IEEE TPDS, doi:10.1109/tpds.2005.35) against its catalog spec (tier1_formal /
exact_numeric_verifier, Distributed & Parallel Computing).

Uses only Python 3.12 standard library (exact Fraction arithmetic).
Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Exact 4-worker heterogeneous star DLT makespan (W=100, linear cost):
   - Equal-split naive baseline: exact makespan = 145.0
   - Reverse-order (slowest link first) continuous DLT: suboptimal makespan
   - Optimal increasing-c_i DLT: strictly minimal makespan
3) Affine startup-cost inversion (S=0 vs S=0.5 per message):
   - Under S=0 (unrealistic linear model), K=20-round scheduling beats K=1.
   - Under S=0.5 (affine model), K=20 incurs 40.0 startup overhead and loses
     badly to K=1, proving linear-only benchmarks misrank multi-round algos.
"""

from __future__ import annotations

import json
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction
from typing import Any

DOI = "10.1109/tpds.2005.35"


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
            "search_query": 'all:"divisible load" AND all:"scheduling"',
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


def optimal_one_round_linear_dlt(
    workers: list[tuple[Fraction, Fraction]], total_load: Fraction
) -> tuple[Fraction, list[Fraction]]:
    """Exact optimal 1-round DLT for fixed worker sequence [(c_i, w_i), ...].

    One-port model: master sends to worker 0, then 1, ..., p-1 sequentially;
    each worker starts computing immediately after receiving its share, and all
    finish simultaneously:
        x_i * w_i = x_{i+1} * (c_{i+1} + w_{i+1})
    """
    p = len(workers)
    ratios = [Fraction(1)] * p
    for i in range(p - 2, -1, -1):
        c_next, w_next = workers[i + 1]
        _, w_i = workers[i]
        ratios[i] = ratios[i + 1] * (c_next + w_next) / w_i
    sum_r = sum(ratios)
    shares = [total_load * r / sum_r for r in ratios]
    makespan = shares[0] * (workers[0][0] + workers[0][1])
    return makespan, shares


def multi_round_uniform_makespan(
    workers: list[tuple[Fraction, Fraction]],
    total_load: Fraction,
    rounds: int,
    startup_s: Fraction,
) -> Fraction:
    """Exact makespan of K uniform rounds using optimal per-round linear shares.

    With affine communication startup S per worker per round (zero-overlap
    sequential rounds with master port occupied for S + x_i*c_i per message):
    In each round of size W/K, worker i receives share_i = alpha_i * (W/K)
    with linear schedule makespan T_round = T_1_linear / K, plus p * S startup
    overhead per round (since master sends p sequential messages of fixed S).
    Here we evaluate exact makespan for sequential K rounds:
    each round takes T_linear/K + (p * S) in exact non-pipelined upper bound,
    or exact event simulation over K rounds with one-port sequential sends!
    """
    _, unit_shares = optimal_one_round_linear_dlt(workers, total_load / rounds)
    master_free = Fraction(0)
    worker_free = [Fraction(0)] * len(workers)
    for _ in range(rounds):
        for i, ((c_i, w_i), x_i) in enumerate(zip(workers, unit_shares)):
            recv_done = master_free + startup_s + x_i * c_i
            master_free = recv_done
            comp_start = max(recv_done, worker_free[i])
            worker_free[i] = comp_start + x_i * w_i
    return max(master_free, max(worker_free))


def dlt_exact_audit() -> dict[str, Any]:
    # 4 heterogeneous workers: (c_i, w_i)
    w_ordered = [
        (Fraction(1, 10), Fraction(1, 2)),
        (Fraction(1, 5), Fraction(1, 1)),
        (Fraction(1, 2), Fraction(2, 1)),
        (Fraction(1, 1), Fraction(4, 1)),
    ]
    w_reversed = list(reversed(w_ordered))
    W = Fraction(100)

    # 1) Equal load splitting (x_i = 25 each) on ordered workers
    t_comm = Fraction(0)
    eq_finishes = []
    for c_i, w_i in w_ordered:
        t_comm += Fraction(25) * c_i
        eq_finishes.append(t_comm + Fraction(25) * w_i)
    eq_makespan = max(eq_finishes)

    ms_opt, shares_opt = optimal_one_round_linear_dlt(w_ordered, W)
    ms_rev, _ = optimal_one_round_linear_dlt(w_reversed, W)

    # 2) Linear (S=0) vs Affine (S=1/2) for 1-round vs 20-round
    s0_k1 = multi_round_uniform_makespan(w_ordered, W, rounds=1, startup_s=Fraction(0))
    s0_k20 = multi_round_uniform_makespan(w_ordered, W, rounds=20, startup_s=Fraction(0))
    s05_k1 = multi_round_uniform_makespan(w_ordered, W, rounds=1, startup_s=Fraction(1, 2))
    s05_k20 = multi_round_uniform_makespan(w_ordered, W, rounds=20, startup_s=Fraction(1, 2))

    return {
        "total_load": 100,
        "equal_split_makespan_exact": str(eq_makespan),
        "equal_split_makespan_float": float(eq_makespan),
        "reverse_order_1round_makespan_exact": str(ms_rev),
        "reverse_order_1round_makespan_float": round(float(ms_rev), 4),
        "optimal_order_1round_makespan_exact": str(ms_opt),
        "optimal_order_1round_makespan_float": round(float(ms_opt), 4),
        "optimal_shares_float": [round(float(x), 4) for x in shares_opt],
        "linear_S0_k1_makespan": round(float(s0_k1), 4),
        "linear_S0_k20_makespan": round(float(s0_k20), 4),
        "affine_S0_5_k1_makespan": round(float(s05_k1), 4),
        "affine_S0_5_k20_makespan": round(float(s05_k20), 4),
        "startup_inversion_k20_beats_k1_at_S0": s0_k20 < s0_k1,
        "startup_inversion_k1_beats_k20_at_S0_5": s05_k1 < s05_k20,
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20038",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "dlt_exact_audit": dlt_exact_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()