#!/usr/bin/env python3
"""Spec audit & exact rational verification for FORM-20101.

Paper: Zhou Wang & Jianlong Chen, "On two open problems about strongly clean rings",
Bull. Austral. Math. Soc. 70 (2004) 279-282, doi:10.1017/s0004972700034493.

Queries Crossref, OpenAlex, and arXiv (stdlib only) to confirm that the paper
already resolved both of Nicholson's 1999 open problems in the negative, and
deterministically verifies Wang & Chen's counterexample over Z_(2) in exact
rational arithmetic.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction

DOI = "10.1017/s0004972700034493"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.read().decode("utf-8")


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / arXiv) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = " ".join((cr.get("abstract") or "").replace("<jats:p>", "").replace("</jats:p>", "").split())
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')}")
    print(f"Crossref citations: {cr.get('is-referenced-by-count')}")
    print(f"Abstract confirms settled status: {'negative answers to both questions' in abstract}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    print(f"OpenAlex ID: {oa['id'].rsplit('/', 1)[-1]} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')}")

    q = urllib.parse.quote('ti:"strongly clean"')
    xml_data = fetch_text(f"https://export.arxiv.org/api/query?search_query={q}&max_results=5")
    root = ET.fromstring(xml_data)
    ns = {"a": "http://www.w3.org/2005/Atom", "os": "http://a9.com/-/spec/opensearch/1.1/"}
    total = root.findtext("os:totalResults", default="0", namespaces=ns)
    print(f"arXiv matches for 'ti:\"strongly clean\"': {total}")


def is_in_z_loc_2(x: Fraction) -> bool:
    return x.denominator % 2 == 1


def is_unit_in_z_loc_2(x: Fraction) -> bool:
    return x != 0 and (x.numerator % 2 != 0) and (x.denominator % 2 != 0)


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat_det(A: list[list[Fraction]]) -> Fraction:
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def verify_counterexample() -> None:
    print("\n=== 2. EXACT VERIFICATION OF WANG-CHEN (2004) COUNTEREXAMPLE ===")
    # Wang & Chen (2004) Example 1: A = [[8, 6], [3, 7]] in M_2(Z_(2))
    A = [[Fraction(8), Fraction(6)], [Fraction(3), Fraction(7)]]
    A_minus_I = [[Fraction(7), Fraction(6)], [Fraction(3), Fraction(6)]]
    det_A = mat_det(A)
    det_AmI = mat_det(A_minus_I)
    print(f"det(A) = {det_A} (unit in Z_(2)? {is_unit_in_z_loc_2(det_A)}) -> E=0 impossible")
    print(f"det(A - I) = {det_AmI} (unit in Z_(2)? {is_unit_in_z_loc_2(det_AmI)}) -> E=I impossible")

    # Nontrivial idempotent E = [[a, b], [c, 1-a]] commuting with A satisfies
    # charpoly condition 73*a^2 - 73*a + 18 = 0 (Eq. (1)-(3) on p. 280).
    disc = 73 * 73 - 4 * 73 * 18
    is_sq = math.isqrt(disc) ** 2 == disc
    p_divs = [d for d in range(1, 19) if 18 % d == 0]
    q_divs = [1, 73]
    candidates = [Fraction(s * p, q) for s in (-1, 1) for p in p_divs for q in q_divs]
    rational_roots = [r for r in candidates if 73 * r * r - 73 * r + 18 == 0]
    print(f"73a^2 - 73a + 18 = 0: discriminant={disc} (square={is_sq}), rational_roots={rational_roots}")
    print("Conclusion: M_2(Z_(2)) is semiperfect over a strongly clean local ring, yet A is NOT strongly clean.")

    # Verify Corollary 4 positive case on T_2(Z_(2)): T = [[2, 1/3], [0, 1/5]] = F + V
    T = [[Fraction(2), Fraction(1, 3)], [Fraction(0), Fraction(1, 5)]]
    F = [[Fraction(1), Fraction(5, 27)], [Fraction(0), Fraction(0)]]
    V = [[Fraction(1), Fraction(4, 27)], [Fraction(0), Fraction(1, 5)]]
    sum_ok = [[F[i][j] + V[i][j] for j in range(2)] for i in range(2)] == T
    idem_ok = mat_mul(F, F) == F
    comm_ok = mat_mul(F, V) == mat_mul(V, F)
    unit_ok = is_unit_in_z_loc_2(mat_det(V)) and all(is_in_z_loc_2(V[i][j]) for i in range(2) for j in range(2))
    print(f"Corollary 4 check T=[[2,1/3],[0,1/5]] in T_2(Z_(2)): "
          f"T=F+V ({sum_ok}), F^2=F ({idem_ok}), FV=VF ({comm_ok}), V in GL_2(Z_(2)) ({unit_ok})")


if __name__ == "__main__":
    audit_literature()
    verify_counterexample()
