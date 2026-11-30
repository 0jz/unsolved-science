#!/usr/bin/env python3
"""Live specification audit script for PHYS-20336 (Open Problems in Haantjes Geometry).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. OpenAlex REST API (doi:10.13140/rg.2.2.17803.55845) for OA access, abstract gap & topics.
  2. arXiv Atom API (1508.04629v2, Tempesta & Tondo) for canonical Haantjes geometry reference.
  3. Exact rational/integer 3D Nijenhuis vs Haantjes torsion tensor evaluation (Fraction arithmetic).
"""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction
from pathlib import Path

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_text(url: str, timeout: int = 20) -> str:
    for attempt in range(3):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8")
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503) and attempt < 2:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def audit_openalex_and_arxiv() -> dict:
    oa = json.loads(fetch_text("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.17803.55845"))
    crossref_status = "ok"
    try:
        fetch_text("https://api.crossref.org/works/10.13140/rg.2.2.17803.55845")
    except urllib.error.HTTPError as exc:
        crossref_status = f"HTTP_{exc.code}"

    arxiv_xml = fetch_text("https://export.arxiv.org/api/query?id_list=1508.04629v2")
    root = ET.fromstring(arxiv_xml)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    entry = root.find("atom:entry", ns)
    arxiv_title = (entry.findtext("atom:title", default="", namespaces=ns) or "").strip().replace("\n", " ")

    return {
        "openalex_id": oa.get("id"),
        "openalex_title": oa.get("title"),
        "authors": [a.get("author", {}).get("display_name") for a in oa.get("authorships", [])],
        "publication_year": oa.get("publication_year"),
        "cited_by_count": oa.get("cited_by_count"),
        "oa_url": (oa.get("open_access") or {}).get("oa_url"),
        "is_oa": (oa.get("open_access") or {}).get("is_oa"),
        "has_abstract_in_openalex": bool(oa.get("abstract_inverted_index")),
        "topics": [
            {"topic": t.get("display_name"), "subfield": (t.get("subfield") or {}).get("display_name")}
            for t in oa.get("topics", [])[:3]
        ],
        "crossref_lookup_status": crossref_status,
        "arxiv_canonical_ref": {"id": "1508.04629v2", "title": arxiv_title},
    }


def eval_nijenhuis_and_haantjes(
    l_fn, x: tuple[Fraction, Fraction, Fraction], h: Fraction
) -> tuple[Fraction, Fraction]:
    """Exact rational evaluation of ||N_L||_1 and ||H_L||_1 at x using exact central differences on affine L."""
    # Exact for polynomial/linear dependence when L(x) is affine in x!
    n = 3

    def mat_vec(m: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
        return [sum(m[i][j] * v[j] for j in range(n)) for i in range(n)]

    def vec_sub(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
        return [u[i] - v[i] for i in range(n)]

    def vec_add(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
        return [u[i] + v[i] for i in range(n)]

    l0 = l_fn(x)
    # Partial derivatives dL/dx_k (exact for affine L)
    dl = []
    for k in range(n):
        xp = list(x)
        xp[k] += h
        lp = l_fn(tuple(xp))
        dl.append([[(lp[i][j] - l0[i][j]) / h for j in range(n)] for i in range(n)])

    # Nijenhuis tensor components N^i_{ab} = N_L(e_a, e_b)^i:
    # N(e_a, e_b) = [L e_a, L e_b] - L([L e_a, e_b] + [e_a, L e_b])  (since [e_a, e_b] = 0)
    # where ([L e_a, L e_b])^i = sum_r (L^r_a d_r L^i_b - L^r_b d_r L^i_a)
    # and   ([L e_a, e_b])^i   = -d_b L^i_a,  ([e_a, L e_b])^i = +d_a L^i_b
    n_tensor = [[[Fraction(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            bracket_ll = [
                sum(l0[r][a] * dl[r][i][b] - l0[r][b] * dl[r][i][a] for r in range(n))
                for i in range(n)
            ]
            bracket_mix = [dl[a][i][b] - dl[b][i][a] for i in range(n)]
            res = vec_sub(bracket_ll, mat_vec(l0, bracket_mix))
            for i in range(n):
                n_tensor[i][a][b] = res[i]

    def eval_n(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
        return [
            sum(n_tensor[i][a][b] * u[a] * v[b] for a in range(n) for b in range(n))
            for i in range(n)
        ]

    # Haantjes tensor H(e_a, e_b) = L^2 N(e_a, e_b) + N(L e_a, L e_b) - L(N(L e_a, e_b) + N(e_a, L e_b))
    nij_norm1 = Fraction(0)
    haa_norm1 = Fraction(0)
    for a in range(n):
        ea = [Fraction(1 if i == a else 0) for i in range(n)]
        lea = mat_vec(l0, ea)
        for b in range(n):
            eb = [Fraction(1 if i == b else 0) for i in range(n)]
            leb = mat_vec(l0, eb)
            nab = [n_tensor[i][a][b] for i in range(n)]
            nij_norm1 += sum(abs(v) for v in nab)
            t1 = mat_vec(l0, mat_vec(l0, nab))
            t2 = eval_n(lea, leb)
            t3 = mat_vec(l0, vec_add(eval_n(lea, eb), eval_n(ea, leb)))
            hab = vec_sub(vec_add(t1, t2), t3)
            haa_norm1 += sum(abs(v) for v in hab)

    return nij_norm1, haa_norm1


def compute_haantjes_verification() -> dict:
    """Verify exact (N_L != 0, H_L == 0) for a coupled 3x3 Haantjes operator vs generic perturbation."""
    x_pt = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5))
    h = Fraction(1, 10)

    # Constant-similarity conjugated affine diagonal operator: A * diag(x1+2*x2, 3*x2-x3, x1+5*x3) * A^-1
    # A = [[1, 1, 0], [0, 1, 1], [0, 0, 1]], A^-1 = [[1, -1, 1], [0, 1, -1], [0, 0, 1]]
    def make_l(perturb: Fraction):
        def l_fn(x: tuple[Fraction, Fraction, Fraction]) -> list[list[Fraction]]:
            x1, x2, x3 = x
            d = [x1 + 2 * x2, 3 * x2 - x3, x1 + 5 * x3]
            a_mat = [[Fraction(1), Fraction(1), Fraction(0)], [Fraction(0), Fraction(1), Fraction(1)], [Fraction(0), Fraction(0), Fraction(1)]]
            a_inv = [[Fraction(1), Fraction(-1), Fraction(1)], [Fraction(0), Fraction(1), Fraction(-1)], [Fraction(0), Fraction(0), Fraction(1)]]
            # Compute A * diag(d) * A_inv + perturb * [[0,0,0],[x3,0,0],[0,0,0]]
            m = [[sum(a_mat[i][k] * d[k] * a_inv[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
            m[1][0] += perturb * x3
            return m
        return l_fn

    n_proper, h_proper = eval_nijenhuis_and_haantjes(make_l(Fraction(0)), x_pt, h)
    n_broken, h_broken = eval_nijenhuis_and_haantjes(make_l(Fraction(1)), x_pt, h)

    if n_proper == 0 or h_proper != 0 or h_broken == 0:
        raise RuntimeError("Haantjes algebraic witness check failed.")

    return {
        "dimension": 3,
        "proper_coupled_haantjes_operator": {
            "exact_Nijenhuis_L1_norm": str(n_proper),
            "exact_Haantjes_L1_norm": str(h_proper),
            "is_Nijenhuis": False,
            "is_Haantjes": True,
        },
        "perturbed_non_haantjes_operator": {
            "exact_Nijenhuis_L1_norm": str(n_broken),
            "exact_Haantjes_L1_norm": str(h_broken),
            "is_Haantjes": False,
        },
    }


def main() -> int:
    provenance = audit_openalex_and_arxiv()
    witness = compute_haantjes_verification()

    summary = {
        "problem_id": "PHYS-20336",
        "provenance_audit": provenance,
        "exact_rational_haantjes_witness": witness,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-phys-20336-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
