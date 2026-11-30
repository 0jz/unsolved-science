#!/usr/bin/env python3
"""Spec audit & deterministic Hardy-Sobolev / Pohozaev loophole checks for FORM-20117.

Paper: G. Cerami, X. Zhong, and W. Zou, "On some nonlinear elliptic PDEs with
Sobolev-Hardy critical exponents and a Li-Lin open problem", Calc. Var. Partial
Differential Equations 54(2):1793-1829 (2015), doi:10.1007/s00526-015-0844-z.

Queries Crossref, OpenAlex, and Springer's public abstract (stdlib only) to
extract the exact PDE (P) missing from the catalog stub, and verifies Hardy-Sobolev
critical exponents 2*(s) and Pohozaev scaling obstructions across parameter choices.
"""

from __future__ import annotations

import json
import re
import urllib.request
from fractions import Fraction

DOI = "10.1007/s00526-015-0844-z"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / Springer) ===")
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

    req = urllib.request.Request(f"https://link.springer.com/article/{DOI}", headers={"User-Agent": "Mozilla/5.0"})
    html = urllib.request.urlopen(req, timeout=20).read().decode("utf-8", errors="ignore")
    m = re.search(r'data-title="Abstract"[^>]*>(.*?)</section>', html, re.S)
    abs_text = " ".join(re.sub(r"<[^>]+>", " ", m.group(1)).split()) if m else ""
    print(f"Springer abstract extracted ({len(abs_text)} chars) | cites Li-Lin 2012 partial answer: "
          f"{'first partial answer to a question proposed by Li and Lin' in abs_text}")


def hardy_sobolev_crit(N: int, s: Fraction) -> Fraction:
    return Fraction(2 * (Fraction(N) - s), N - 2)


def pohozaev_coeff(N: int, s1: Fraction, p: Fraction) -> Fraction:
    """Coefficient (N - s1)/(p + 1) - (N - 2)/2 multiplying lambda * int u^{p+1}/|x|^{s1}."""
    return (Fraction(N) - s1) / (p + 1) - Fraction(N - 2, 2)


def audit_pde_parameters() -> None:
    print("\n=== 2. DETERMINISTIC HARDY-SOBOLEV & POHOZAEV PARAMETER CHECKS ===")
    # Check exact cancellation at critical exponent p = 2*(s1) - 1, and positive
    # subcritical Pohozaev coefficient for 1 <= p < 2*(s1) - 1.
    for N, s1, s2, p in [
        (3, Fraction(0), Fraction(0), Fraction(1)),        # Brezis-Nirenberg 1983 (p=1, 2*(0)=6)
        (4, Fraction(1, 2), Fraction(1), Fraction(2)),     # Mixed Hardy-Sobolev subcritical p=2 < 2*(1/2)-1 = 5/2
        (4, Fraction(1, 2), Fraction(1), Fraction(5, 2)),  # Double-critical p = 2*(1/2)-1 = 5/2
    ]:
        c1 = hardy_sobolev_crit(N, s1)
        c2 = hardy_sobolev_crit(N, s2)
        poh = pohozaev_coeff(N, s1, p)
        print(f"  N={N}, s1={s1}, s2={s2}, p={p}: 2*(s1)={c1}, 2*(s2)={c2}, pohozaev_coeff={poh}")

    print("Loophole summary: Without fixing (N, s1, s2, p, sign(lambda), 0 in Omega vs 0 in dOmega), "
          "agents can pick settled Brezis-Nirenberg (s1=s2=0, p=1), Pohozaev-nonexistence (lambda<0, "
          "star-shaped 0 in Omega -> 0 positive solutions), or already-proved Cerami-Zhong-Zou 2015 cases.")


if __name__ == "__main__":
    audit_literature()
    audit_pde_parameters()
