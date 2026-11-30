#!/usr/bin/env python3
"""Spec audit & numerical MZV check for FORM-20120.

Paper: Douglas Bowman and David M. Bradley, "Resolution of Some Open Problems
Concerning Multiple Zeta Evaluations of Arbitrary Depth", Compositio Mathematica
139(1):85-100 (2003), doi:10.1023/b:comp.0000005036.52387.da.

Queries Crossref and OpenAlex (stdlib only) confirming that the source paper
already settled all three Borwein-Bradley-Broadhurst conjectures (Theorems 1-4),
and verifies Theorem 1 (n=1) and Theorem 2 (n=1) via O(N) prefix-sum MZV checks.
"""

from __future__ import annotations

import json
import math
import urllib.request

DOI = "10.1023/b:comp.0000005036.52387.da"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = " ".join((cr.get("abstract") or "").replace("<jats:p>", "").replace("</jats:p>", "").split())
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")
    print(f"Abstract confirms settled conjectures: "
          f"{'settle three of the remaining outstanding conjectures' in abstract.lower()}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    print(f"OpenAlex ID: {oa['id'].rsplit('/', 1)[-1]} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')}")


def verify_mzv_theorems(n_max: int = 50000) -> None:
    print(f"\n=== 2. NUMERICAL VERIFICATION OF BOWMAN-BRADLEY THEOREMS 1 & 2 (N={n_max}) ===")
    # Single-pass O(N) prefix accumulation for zeta(3, 1, 3) and zeta(2, 1, 3)
    acc_3 = 0.0
    acc_13 = 0.0
    z_313 = 0.0
    z_213 = 0.0
    z3 = 0.0
    z7 = 0.0
    for n in range(1, n_max + 1):
        inv_n = 1.0 / n
        inv_n2 = inv_n * inv_n
        inv_n3 = inv_n2 * inv_n
        inv_n7 = inv_n3 * inv_n3 * inv_n
        z_313 += inv_n3 * acc_13
        z_213 += inv_n2 * acc_13
        acc_13 += inv_n * acc_3
        acc_3 += inv_n3
        z3 += inv_n3
        z7 += inv_n7

    # Exact Theorem 1 (n=1): zeta(3,1,3) = (pi^4 / 360)*zeta(3) - (1/4)*zeta(7)
    rhs_t1 = (math.pi ** 4 / 360.0) * z3 - 0.25 * z7
    # Exact Theorem 2 (n=1): zeta(2,1,3) = zeta(3)^2 - (13 * pi^6 / 15120)
    rhs_t2 = z3 * z3 - (13.0 * (math.pi ** 6) / 15120.0)
    print(f"Theorem 1 (n=1) zeta(3,1,3): partial={z_313:.10f}, exact_RHS={rhs_t1:.10f}, diff={abs(z_313 - rhs_t1):.2e}")
    print(f"Theorem 2 (n=1) zeta(2,1,3): partial={z_213:.8f}, exact_RHS={rhs_t2:.8f}, diff={abs(z_213 - rhs_t2):.2e}")


if __name__ == "__main__":
    audit_literature()
    verify_mzv_theorems()
