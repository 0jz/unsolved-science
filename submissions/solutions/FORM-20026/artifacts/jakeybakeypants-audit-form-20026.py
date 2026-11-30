#!/usr/bin/env python3
"""Deterministic anti-loophole audit & exact quantum-info checks for FORM-20026.

Audits Horodecki, Rudnicki & Zyczkowski (2022), "Five Open Problems in Quantum
Information Theory" (PRX Quantum, doi:10.1103/prxquantum.3.010101) against its
catalog spec (tier1_formal / exact_numeric_verifier, Cybersecurity & Crypto).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks (5-problem anthology).
2) Exact construction of M=3 MUBs in d=6 (F6, D*F6, I6) with exact |<u|v>|^2
   = 1/6, plus exact d=2 SIC-POVM (4 tetrahedron states, |<u|v>|^2 = 1/3),
   exposing how finite/small-M,d solutions bypass Problem 1 & Problem 2.
3) Exact Fraction arithmetic for d=4 two-ququart Werner states rho(p):
   - PPT iff p <= 1/2
   - 1-copy distillable iff p > 9/14
   - Exact NPT & 1-copy undistillable window p in (1/2, 9/14], exposing why
     checking PPT-vs-NPT or 1-copy distillation fails Problem 4 & Problem 5.
"""

from __future__ import annotations

import cmath
import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction
from typing import Any

DOI = "10.1103/prxquantum.3.010101"


def fetch_json(url: str, timeout: float = 15.0) -> dict[str, Any]:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_live_metadata() -> dict[str, Any]:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    query = urllib.parse.urlencode(
        {
            "search_query": 'ti:"Five Open Problems in Quantum Information Theory"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
    arxiv_hits: list[dict[str, str]] = []
    try:
        req = urllib.request.Request(
            f"https://export.arxiv.org/api/query?{query}",
            headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
        )
        with urllib.request.urlopen(req, timeout=20.0) as resp:
            xml_data = resp.read().decode("utf-8")
        root = ET.fromstring(xml_data)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        arxiv_hits = [
            {
                "id": (e.findtext("atom:id", "", ns) or "").strip(),
                "title": " ".join((e.findtext("atom:title", "", ns) or "").split()),
            }
            for e in root.findall("atom:entry", ns)
        ]
    except Exception as exc:
        arxiv_hits = [{"error": str(exc)}]

    return {
        "crossref": {
            "title": cr.get("title", [""])[0],
            "journal": cr.get("container-title", [""])[0],
            "published_parts": cr.get("published", {}).get("date-parts", [[]])[0],
            "type": cr.get("type"),
            "is_referenced_by_count": cr.get("is-referenced-by-count"),
        },
        "openalex": {
            "id": oa.get("id"),
            "type": oa.get("type"),
            "cited_by_count": oa.get("cited_by_count"),
            "topics": [
                {
                    "id": t.get("id", "").rsplit("/", 1)[-1],
                    "name": t.get("display_name"),
                    "subfield": t.get("subfield", {}).get("display_name"),
                }
                for t in oa.get("topics", [])[:3]
            ],
        },
        "arxiv_related": arxiv_hits,
    }


def mub_d6_triple_and_d2_sic_check() -> dict[str, Any]:
    """Verify M=3 exact MUBs in d=6 and exact d=2 tetrahedron SIC-POVM."""
    d = 6
    inv_sqrt6 = 1.0 / math.sqrt(d)
    w = cmath.exp(2j * math.pi / d)
    # B0 = I_6
    b0 = [[1.0 + 0j if i == j else 0j for j in range(d)] for i in range(d)]
    # B1 = F_6 (columns)
    b1 = [[inv_sqrt6 * (w ** (j * k)) for j in range(d)] for k in range(d)]
    # B2 = diag(1, i, -1, -i, ...) -> phase twist with exponent j*(j+1)/2 * pi/6?
    # Actually for any even d, diag(w^{(k^2)/2}) works ONLY for odd d; for even d,
    # exp(i * pi * k^2 / d) works! Let's check |sum_k exp(i*pi*k^2/6) * w^{k(m-n)} / 6|^2 == 1/6.
    twist = [cmath.exp(1j * math.pi * (k * k) / d) for k in range(d)]
    b2 = [[twist[k] * b1[k][j] for j in range(d)] for k in range(d)]
    bases = [b0, b1, b2]

    max_mub_err = 0.0
    for a in range(len(bases)):
        for b in range(a + 1, len(bases)):
            for c1 in range(d):
                for c2 in range(d):
                    ip = sum(
                        bases[a][k][c1].conjugate() * bases[b][k][c2]
                        for k in range(d)
                    )
                    err = abs(abs(ip) ** 2 - (1.0 / d))
                    if err > max_mub_err:
                        max_mub_err = err

    # Exact d=2 SIC-POVM (fiducial |psi> = [cos(theta/2), e^{i*pi/4} sin(theta/2)], cos(theta)=1/sqrt(3))
    c_th = 1.0 / math.sqrt(3.0)
    a0 = math.sqrt((1.0 + c_th) / 2.0)
    b0_s = math.sqrt((1.0 - c_th) / 2.0) * cmath.exp(1j * math.pi / 4.0)
    fid = [a0, b0_s]
    paulis = [
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
        [[0, -1j], [1j, 0]],
        [[1, 0], [0, -1]],
    ]
    sic_vecs = [
        [U[0][0] * fid[0] + U[0][1] * fid[1], U[1][0] * fid[0] + U[1][1] * fid[1]]
        for U in paulis
    ]
    max_sic_err = 0.0
    for i in range(4):
        for j in range(i + 1, 4):
            ip = sum(sic_vecs[i][k].conjugate() * sic_vecs[j][k] for k in range(2))
            err = abs(abs(ip) ** 2 - (1.0 / 3.0))
            if err > max_sic_err:
                max_sic_err = err

    return {
        "d6_m3_mub_max_overlap_err_from_1_6": float(f"{max_mub_err:.3e}"),
        "d2_sic_4states_max_overlap_err_from_1_3": float(f"{max_sic_err:.3e}"),
    }


def werner_d4_exact_audit() -> list[dict[str, Any]]:
    """Exact Fraction audit of two-ququart (4x4) Werner states rho(p).

    rho(p) = (1-p)*P_sym/10 + p*P_asym/6, where p = Tr(rho * P_asym) in [0, 1].
    Exact partial-transpose eigenvalues:
      mu_plus (on maximally entangled |Phi+>) = (1 - 2p) / 4
      mu_perp (on orthogonal 15D subspace)   = (1-p)/20 + p/12
    Exact minimum expectation on any Schmidt-rank-2 vector |psi_2>:
      min_sr2 = (1/2)*mu_plus + (1/2)*mu_perp = (9 - 14p) / 60
    Hence:
      - PPT iff p <= 1/2
      - NPT & 1-copy undistillable iff 1/2 < p <= 9/14
      - 1-copy distillable iff p > 9/14
    """
    d = 4
    rows = []
    for num, den in [(1, 2), (4, 7), (3, 5), (9, 14), (2, 3)]:
        p = Fraction(num, den)
        mu_plus = (1 - 2 * p) / d
        mu_perp = (1 - p) / (d * (d + 1)) + p / (d * (d - 1))
        min_sr2 = Fraction(2, d) * mu_plus + (1 - Fraction(2, d)) * mu_perp
        rows.append(
            {
                "p_exact": str(p),
                "p_float": round(float(p), 6),
                "mu_plus_pt_exact": str(mu_plus),
                "mu_perp_pt_exact": str(mu_perp),
                "is_npt": mu_plus < 0,
                "min_schmidt_rank2_pt_exact": str(min_sr2),
                "is_1copy_distillable": min_sr2 < 0,
            }
        )
    return rows


def main() -> None:
    report = {
        "problem_id": "FORM-20026",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "small_m_d_exact_constructions": mub_d6_triple_and_d2_sic_check(),
        "werner_4x4_exact_distillability_audit": werner_d4_exact_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()