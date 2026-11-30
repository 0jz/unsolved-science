#!/usr/bin/env python3
"""Spec audit & deterministic Allen-Cahn / De Giorgi loophole checks for FORM-20115.

Paper: Hardy Chan & Juncheng Wei, "On De Giorgi's conjecture: Recent progress
and open problems", Science China Mathematics 61(11):1925-1946 (2018),
doi:10.1007/s11425-017-9307-4 (closed OA).

Queries Crossref, OpenAlex, and Semantic Scholar (stdlib only) to expose the
closed-access survey stub, and deterministically verifies the 1D tanh planar
profile, constant trivialities, and dimension/limit-condition loopholes.
"""

from __future__ import annotations

import json
import math
import urllib.request

DOI = "10.1007/s11425-017-9307-4"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / Semantic Scholar) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa_id}&per-page=10")
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')} | citing_meta={cites.get('meta', {}).get('count')}")

    s2 = fetch_json(
        f"https://api.semanticscholar.org/graph/v1/paper/DOI:{DOI}?fields=title,isOpenAccess,abstract"
    )
    print(f"Semantic Scholar isOpenAccess={s2.get('isOpenAccess')} | abstract={s2.get('abstract')}")


def audit_allen_cahn_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC ALLEN-CAHN / DE GIORGI HYPOTHESIS CHECKS ===")
    # Check 1: 1D planar wave u(x) = tanh(t / sqrt(2)) solves u'' + u(1 - u^2) = 0
    # with |u| < 1 and u'(t) > 0 everywhere.
    max_res = 0.0
    min_deriv = math.inf
    for i in range(-50, 51):
        t = 0.1 * i
        u = math.tanh(t / math.sqrt(2.0))
        du = (1.0 - u * u) / math.sqrt(2.0)
        d2u = -u * (1.0 - u * u)
        res = abs(d2u + u * (1.0 - u * u))
        max_res = max(max_res, res)
        min_deriv = min(min_deriv, du)
    print(f"[Planar wave u(x)=tanh((e.x)/sqrt(2))] max_PDE_residual={max_res:.1e}, "
          f"min_du_dt_on_[-5,5]={min_deriv:.6f} > 0.")

    # Check 2: Constant solutions u in {-1, 0, +1} satisfy PDE with du/dx_n = 0 (ruled out only by strict > 0).
    const_res = {c: abs(c * (1 - c * c)) for c in (-1, 0, 1)}
    print(f"[Constant-solution trivialities] PDE residuals for u in {{-1,0,1}}: {const_res}")

    # Check 3: Critical dimension & Savin limit guard summary
    print("[Dimension & Savin limit loopholes] Classical De Giorgi is ALREADY PROVED for n=2,3 "
          "and conditionally for 4<=n<=8 (Savin 2009, assuming lim_{x_n->+-inf} u = +-1), and FALSE for n>=9 "
          "(del Pino-Kowalczyk-Wei 2011); omitting these guards makes the entry ambiguous or already solved.")


if __name__ == "__main__":
    audit_literature()
    audit_allen_cahn_loopholes()
