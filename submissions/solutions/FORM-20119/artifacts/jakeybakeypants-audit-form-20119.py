#!/usr/bin/env python3
"""Spec audit & exact Riordan-group involution verification for FORM-20119.

Paper: Gi-Sang Cheon and Hana Kim, "Simple proofs of open problems about the
structure of involutions in the Riordan group", Linear Algebra and its
Applications 428(4):930-940 (2008 / online 2007), doi:10.1016/j.laa.2007.08.027.

Queries Crossref and OpenAlex (stdlib only) to expose the "Simple proofs of
open problems..." false-positive stub and subsequent 2009-2021 involution
characterizations, and verifies exact 6x6 Riordan involution vs. pseudo-involution
identities over Q.
"""

from __future__ import annotations

import json
import math
import urllib.request
from fractions import Fraction

DOI = "10.1016/j.laa.2007.08.027"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    title = cr.get("title", [""])[0]
    print(f"Crossref title: {title}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")
    print(f"Title confirms source paper already proved open problems: "
          f"{title.lower().startswith('simple proofs of open problems')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa_id}&sort=cited_by_count:desc&per-page=10")
    inv_followups = [
        f"{w.get('publication_year')}: {w.get('title')}"
        for w in cites.get("results", [])
        if "involution" in (w.get("title") or "").lower() or "finite order" in (w.get("title") or "").lower()
    ]
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')} | citing_meta={cites.get('meta', {}).get('count')}")
    print(f"Key follow-up involution/finite-order papers ({len(inv_followups)}):")
    for item in inv_followups:
        print(f"  - {item}")


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def audit_riordan_involutions() -> None:
    print("\n=== 2. EXACT 6x6 RIORDAN INVOLUTION VS. PSEUDO-INVOLUTION CHECK ===")
    N = 6
    I = [[Fraction(1 if i == j else 0) for j in range(N)] for i in range(N)]
    # Pascal matrix P = (1/(1-z), z/(1-z)) has P_{n,k} = binom(n, k): pseudo-involution!
    P = [[Fraction(math.comb(n, k) if k <= n else 0) for k in range(N)] for n in range(N)]
    # Signed Pascal P_- = (1/(1-z), -z/(1-z)) has (P_-)_{n,k} = (-1)^k * binom(n, k): true involution!
    P_inv = [[Fraction(((-1) ** k) * math.comb(n, k) if k <= n else 0) for k in range(N)] for n in range(N)]
    # Diagonal sign matrix M = (1, -z)
    M = [[Fraction((-1) ** n if n == k else 0) for k in range(N)] for n in range(N)]

    p_sq_is_id = mat_mul(P, P) == I
    p_inv_sq_is_id = mat_mul(P_inv, P_inv) == I
    pseudo_sq_is_id = mat_mul(mat_mul(P, M), mat_mul(P, M)) == I
    print(f"P^2 == I? {p_sq_is_id} (P is a pseudo-involution: (P*M)^2 == I is {pseudo_sq_is_id})")
    print(f"P_-^2 == I? {p_inv_sq_is_id} (exact Riordan involution (1/(1-z), -z/(1-z)))")


if __name__ == "__main__":
    audit_literature()
    audit_riordan_involutions()
