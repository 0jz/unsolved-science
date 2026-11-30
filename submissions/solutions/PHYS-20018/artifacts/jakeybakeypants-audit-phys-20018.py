#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20018 (33 forestry OR open problems).

1. Queries live Crossref and OpenAlex APIs for the target survey paper
   (Ronnqvist et al. 2015, Annals of Operations Research,
   DOI 10.1007/s10479-015-1907-4) to verify exact metadata and citations.
2. Runs exact combinatorial checks on Unit-Restriction Model (URM) spatial
   harvest scheduling (two planar 4-stand adjacency clusters K4 + K4, each
   stand worth 100.0 timber units) and multi-period sustained-yield checks:
   (a) Pairwise-edge LP relaxation (x_u + x_v <= 1, x_i in [0, 1]): fractional
       x_i = 0.5 yields 400.0 (4.0 stands), whereas exact brute-force binary
       IP (x_i in {0, 1} over all 2^8 = 256 schedules) yields only 200.0
       (2 stands)—an exact 100.0% integrality gap unless binary integrality
       and clique/maximal-independent-set cuts are enforced.
   (b) Even-flow omission check over T=5 periods (5% discount rate/period):
       omitting non-declining yield allows harvesting 100% of allowed volume
       in Period 1 (0 in Periods 2-5), vs. steady 20%/period sustained flow.
"""

from __future__ import annotations

import json
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            msg = json.loads(resp.read().decode("utf-8"))["message"]
        return {
            "doi": msg.get("DOI"),
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "journal": (msg.get("container-title") or [""])[0],
            "cited_by_crossref": msg.get("is-referenced-by-count"),
            "title": (msg.get("title") or [""])[0],
        }
    except urllib.error.HTTPError as exc:
        return {"doi": doi, "status": f"http_{exc.code}"}


def fetch_openalex_doi(doi: str) -> dict:
    url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))
    src = (msg.get("primary_location") or {}).get("source") or {}
    return {
        "openalex_id": msg.get("id"),
        "type": msg.get("type"),
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def main() -> None:
    doi = "10.1007/s10479-015-1907-4"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC FORESTRY URM ADJACENCY & EVEN-FLOW CHECKS ===")
    # 8 planar stands forming two K4 adjacency clusters: {0,1,2,3} and {4,5,6,7}, plus bridge edge (3,4)
    n_stands = 8
    edges = [
        (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
        (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
        (3, 4),
    ]
    value_per_stand = 100.0

    # Pairwise LP relaxation: x_i = 0.5 satisfies x_u + x_v = 1.0 <= 1.0 for every edge
    x_lp = [0.5] * n_stands
    assert all(x_lp[u] + x_lp[v] <= 1.0 + 1e-12 for u, v in edges)
    lp_obj = sum(x_lp) * value_per_stand

    # Exact binary IP optimum via exhaustive enumeration of 2^8 = 256 schedules
    best_ip_obj = 0.0
    feasible_count = 0
    for mask in range(1 << n_stands):
        ok = True
        for u, v in edges:
            if ((mask >> u) & 1) and ((mask >> v) & 1):
                ok = False
                break
        if ok:
            feasible_count += 1
            val = mask.bit_count() * value_per_stand
            if val > best_ip_obj:
                best_ip_obj = val

    integrality_gap_pct = 100.0 * (lp_obj - best_ip_obj) / best_ip_obj

    # Multi-period NPV vs sustained even-flow over T=5 periods (discount r=0.10/period)
    r_disc = 0.10
    total_vol = 100.0
    myopic_npv = total_vol  # 100% harvested in t=0 -> 0 in t=1..4
    even_flow_npv = sum((total_vol / 5.0) / ((1.0 + r_disc) ** t) for t in range(5))
    npv_boost_pct = 100.0 * (myopic_npv - even_flow_npv) / even_flow_npv

    print(f"Planar 8-stand URM graph: feasible binary schedules={feasible_count}/256")
    print(f"Pairwise LP relaxation={lp_obj:.1f} vs Exact binary IP={best_ip_obj:.1f} (+{integrality_gap_pct:.1f}% integrality gap!)")
    print(f"Even-flow omission (T=5, r=10%): myopic NPV={myopic_npv:.2f} (0 yield in periods 2-5) vs even-flow NPV={even_flow_npv:.2f} (+{npv_boost_pct:.2f}% fake NPV)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "n_stands": n_stands,
        "n_edges": len(edges),
        "feasible_binary_schedules": feasible_count,
        "pairwise_lp_obj": lp_obj,
        "exact_binary_ip_obj": best_ip_obj,
        "integrality_gap_pct": round(integrality_gap_pct, 2),
        "myopic_npv_period1_dump": myopic_npv,
        "even_flow_npv": round(even_flow_npv, 4),
        "myopic_fake_npv_boost_pct": round(npv_boost_pct, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
