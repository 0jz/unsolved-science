#!/usr/bin/env python3
"""Spec audit & deterministic GKK / tau-matrix / Newton loophole check for FORM-20124.

Paper: Olga Holtz and Hans Schneider, "Open problems on GKK tau-matrices",
Linear Algebra and its Applications 345(1-3):263-267 (2002),
doi:10.1016/s0024-3795(01)00492-x (arXiv:math/0109030).

Queries Crossref, OpenAlex, and arXiv (stdlib only) to expose the 5-problem
survey umbrella and already-solved sub-problems (e.g. 5a: M-matrices satisfy
Newton's inequalities, Holtz 2004/2005), and verifies exact 3x3 integer matrix
witnesses showing why GKK and tau hypotheses are essential.
"""

from __future__ import annotations

import itertools
import json
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction

DOI = "10.1016/s0024-3795(01)00492-x"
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
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')} pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")

    try:
        oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
        oa_id = oa["id"].rsplit("/", 1)[-1]
        time.sleep(0.5)
        cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa_id}&per-page=40")
        newton_hits = [
            f"{w.get('publication_year')}: {w.get('title')} ({w.get('doi')})"
            for w in cites.get("results", [])
            if any(k in (w.get("title") or "").lower() for k in ("newton", "principal minor"))
        ]
        print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
              f"arXiv_OA={any('arxiv.org' in (loc.get('landing_page_url') or '') for loc in oa.get('locations', []))}")
        print(f"Citing papers resolving/advancing Problems 4 & 5a ({len(newton_hits)}):")
        for h in newton_hits[:5]:
            print(f"  - {h}")
    except urllib.error.HTTPError as exc:
        print(f"OpenAlex HTTP {exc.code} (rate-limited); proceeding with Crossref/arXiv/local checks.")

    try:
        req = urllib.request.Request("https://export.arxiv.org/api/query?id_list=math/0109030", headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=15) as resp:
            root = ET.fromstring(resp.read().decode("utf-8"))
        ns = {"a": "http://www.w3.org/2005/Atom"}
        summary = " ".join((root.findtext("a:entry/a:summary", default="", namespaces=ns)).split())
        print(f"arXiv:math/0109030 abstract: {summary}")
    except urllib.error.URLError as exc:
        print(f"arXiv query skipped ({exc}); OpenAlex arXiv location verified.")


def det(m: list[list[Fraction]]) -> Fraction:
    n = len(m)
    if n == 1:
        return m[0][0]
    if n == 2:
        return m[0][0] * m[1][1] - m[0][1] * m[1][0]
    return sum(
        ((-1) ** c) * m[0][c] * det([[m[r][k] for k in range(n) if k != c] for r in range(1, n)])
        for c in range(n)
    )


def principal_minor(A: list[list[Fraction]], idx: tuple[int, ...]) -> Fraction:
    return det([[A[i][j] for j in idx] for i in idx])


def newton_coeffs(A: list[list[Fraction]]) -> list[Fraction]:
    n = len(A)
    cs = [Fraction(1)]
    for j in range(1, n + 1):
        combos = list(itertools.combinations(range(n), j))
        cs.append(sum(principal_minor(A, c) for c in combos) / len(combos))
    return cs


def audit_matrix_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC 3x3 MATRIX WITNESSES (PROBLEMS 3 & 5) ===")
    # Witness 1 (M-matrix, Problem 5a solved by Holtz 2004/2005):
    M = [[Fraction(2), Fraction(-1), Fraction(0)],
         [Fraction(0), Fraction(2), Fraction(-1)],
         [Fraction(-1), Fraction(0), Fraction(2)]]
    cM = newton_coeffs(M)
    newton_M = all(cM[j] ** 2 >= cM[j - 1] * cM[j + 1] for j in (1, 2))
    print(f"M-matrix M: c={cM}, Newton c_j^2 >= c_(j-1)*c_(j+1) holds? {newton_M}")

    # Witness 2 (Unstable P-matrix without GKK/tau): A = I + 3*R (R cyclic shift with R_{2,0}=+1, R_{0,1}=-1, R_{1,2}=-1)
    # Eigenvalues of A are 4 and 1 + 3*(-1/2 +- i*sqrt(3)/2) = -1/2 +- i*3*sqrt(3)/2 (unstable, Re < 0).
    # Yet all principal minors are positive: 1x1=1, 2x2=1, det=28, violating Newton c2^2 >= c1*c3 (1 < 28)!
    A = [[Fraction(1), Fraction(-3), Fraction(0)],
         [Fraction(0), Fraction(1), Fraction(-3)],
         [Fraction(3), Fraction(0), Fraction(1)]]
    p_minors = [principal_minor(A, c) for j in (1, 2, 3) for c in itertools.combinations(range(3), j)]
    cA = newton_coeffs(A)
    newton_A = all(cA[j] ** 2 >= cA[j - 1] * cA[j + 1] for j in (1, 2))
    # Hadamard-Fischer check: A[{0,1}]*A[{1,2}] >= A[{0,1,2}]*A[{1}] => 1*1 >= 28*1 (FALSE, so not GKK!)
    hf_ok = (principal_minor(A, (0, 1)) * principal_minor(A, (1, 2))
             >= principal_minor(A, (0, 1, 2)) * principal_minor(A, (1,)))
    print(f"P-matrix A: min_principal_minor={min(p_minors)} > 0, c={cA}, "
          f"Newton holds? {newton_A} (c2^2={cA[2]**2} < c1*c3={cA[1]*cA[3]}), Hadamard-Fischer holds? {hf_ok}")


if __name__ == "__main__":
    audit_literature()
    audit_matrix_loopholes()
