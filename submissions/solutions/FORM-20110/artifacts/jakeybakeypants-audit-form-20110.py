#!/usr/bin/env python3
"""Spec audit & deterministic VDB-index loophole checks for FORM-20110.

Paper: K. C. Das, S. Elumalai, and S. Balachandran, "Open problems on the
exponential vertex-degree-based topological indices of graphs",
Discrete Applied Mathematics 293 (2021) 38-49, doi:10.1016/j.dam.2021.01.018.

Queries Crossref and OpenAlex (stdlib only) to confirm the multi-problem survey
and 2022-2026 papers already resolving several of its sub-problems, and computes
exact exponential VDB indices on all 3 trees of order n=5 showing conflicting
extremizers and the transcendental/div-by-zero exact-numeric loopholes.
"""

from __future__ import annotations

import json
import math
import urllib.request

DOI = "10.1016/j.dam.2021.01.018"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')} pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa_id}&per-page=50")
    titles = [w.get("title", "") for w in cites.get("results", [])]
    resolved = [
        f"{w.get('publication_year')}: {w.get('title')}"
        for w in cites.get("results", [])
        if any(k in (w.get("title") or "").lower() for k in ("solution", "resolving", "open problem"))
    ]
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')} | citing_fetched={len(titles)}")
    print(f"Citing papers explicitly addressing/solving open problems ({len(resolved)}):")
    for item in resolved:
        print(f"  - {item}")


def exp_vdb_indices(edges: list[tuple[int, int]]) -> dict[str, float]:
    e_m2 = sum(math.exp(du * dv) for du, dv in edges)
    e_r = sum(math.exp(1.0 / math.sqrt(du * dv)) for du, dv in edges)
    e_azi = sum(math.exp(((du * dv) / (du + dv - 2)) ** 3) for du, dv in edges)
    return {"e_M2": e_m2, "e_R": e_r, "e_AZI": e_azi}


def audit_extremal_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC VDB-INDEX EXTREMAL & VERIFIER CHECKS (n=5 TREES) ===")
    trees = {
        "P_5": [(1, 2), (2, 2), (2, 2), (2, 1)],
        "Broom_5": [(1, 3), (1, 3), (3, 2), (2, 1)],
        "K_{1,4}": [(1, 4), (1, 4), (1, 4), (1, 4)],
    }
    results = {name: exp_vdb_indices(edges) for name, edges in trees.items()}
    for name, vals in results.items():
        print(f"  {name:8s} -> e_M2={vals['e_M2']:8.3f}, e_R={vals['e_R']:6.3f}, e_AZI={vals['e_AZI']:9.3f}")

    max_m2 = max(results, key=lambda k: results[k]["e_M2"])
    max_r = max(results, key=lambda k: results[k]["e_R"])
    max_azi = max(results, key=lambda k: results[k]["e_AZI"])
    print(f"Extremal maximizers diverge at n=5: max(e_M2)={max_m2}, max(e_R)={max_r}, max(e_AZI)={max_azi}.")
    print("Note: e_AZI also divides by zero on K_2 ((1,1) -> du+dv-2=0), requiring n >= 3 connected graphs.")


if __name__ == "__main__":
    audit_literature()
    audit_extremal_loopholes()
