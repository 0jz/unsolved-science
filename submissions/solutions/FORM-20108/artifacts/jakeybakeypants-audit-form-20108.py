#!/usr/bin/env python3
"""Spec audit & deterministic measure-rigidity loophole check for FORM-20108.

Paper: Alexander Gorodnik, "Open problems in dynamics and related fields",
Journal of Modern Dynamics 1(1):1-35 (2007), doi:10.3934/jmd.2007.1.1 (closed OA).

Queries Crossref, OpenAlex, and arXiv (stdlib only) to document the closed-access
AIM workshop problem collection and subsequent landmark resolutions (2009-2026),
and runs a deterministic check on x2 and (x2, x3) mod 1 illustrating how omitting
rank and positive-entropy hypotheses creates trivial measure-rigidity loopholes.
"""

from __future__ import annotations

import json
import math
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction

DOI = "10.3934/jmd.2007.1.1"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / arXiv) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {authors} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')}")
    print(f"Crossref citations: {cr.get('is-referenced-by-count')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(
        f"https://api.openalex.org/works?filter=cites:{oa_id}&sort=cited_by_count:desc&per-page=15"
    )
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')} | "
          f"citing_works_total={cites.get('meta', {}).get('count')}")
    landmarks = [
        f"{w.get('publication_year')}: {w.get('title')}"
        for w in cites.get("results", [])[:5]
    ]
    print("Top citing follow-up papers:")
    for item in landmarks:
        print(f"  - {item}")

    q = urllib.parse.quote('ti:"Open problems in dynamics" AND au:Gorodnik')
    try:
        req = urllib.request.Request(
            f"https://export.arxiv.org/api/query?search_query={q}&max_results=3",
            headers={"User-Agent": UA},
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            root = ET.fromstring(resp.read().decode("utf-8"))
        ns = {"os": "http://a9.com/-/spec/opensearch/1.1/"}
        print(f"arXiv exact title matches: {root.findtext('os:totalResults', default='0', namespaces=ns)}")
    except urllib.error.HTTPError as exc:
        print(f"arXiv query HTTP {exc.code} (rate-limited).")


def audit_rigidity_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC DYNAMICAL-RIGIDITY LOOPHOLE CHECKS ===")
    # On T^1 = R/Z, compare rank-1 (x2 mod 1) vs rank-2 (<x2, x3> mod 1):
    # (1) Zero-entropy finite invariant orbit {1/5, 2/5, 4/5, 3/5} exists for BOTH x2 and x3!
    orbit_5 = [Fraction(k, 5) for k in (1, 2, 4, 3)]
    x2_closed = all(((2 * x) % 1) in orbit_5 for x in orbit_5)
    x3_closed = all(((3 * x) % 1) in orbit_5 for x in orbit_5)
    print(f"[Loophole A - Missing positive-entropy guard] "
          f"Finite orbit {{1/5,2/5,4/5,3/5}} invariant under x2 ({x2_closed}) and x3 ({x3_closed}) "
          f"-> non-Lebesgue zero-entropy invariant measure exists even in higher rank.")

    # (2) Rank-1 (x2 alone) admits positive-entropy non-Lebesgue Bernoulli measures (p, 1-p).
    p = 0.25
    h_bernoulli = -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))
    print(f"[Loophole B - Rank-1 vs Higher-Rank] Rank-1 x2 admits non-Lebesgue Bernoulli measure "
          f"(p={p}) with positive entropy h={h_bernoulli:.6f} bits < 1, impossible under rank-2 <x2,x3> (Rudolph).")


if __name__ == "__main__":
    audit_literature()
    audit_rigidity_loopholes()
