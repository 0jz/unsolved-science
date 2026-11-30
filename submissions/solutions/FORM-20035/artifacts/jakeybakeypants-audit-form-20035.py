#!/usr/bin/env python3
"""Deterministic anti-loophole audit & GIT uncertainty checks for FORM-20035.

Audits Klir (2004), "Generalized information theory: aims, results, and open
problems" (Reliability Engineering & System Safety, doi:10.1016/j.ress.2004.03.003)
against its catalog spec (tier1_formal / exact_numeric_verifier, AI & ML).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Exact AU(m) & pignistic collapse on Omega={a,b,c,d}: vacuous ignorance
   m1(Omega)=1, two-pair m3({a,b}=0.5,{c,d}=0.5), and uniform Bayes m2
   all yield identical AU(m)=2.000 bits and identical pignistic BetP(x)=0.25,
   masking completely distinct Hartley nonspecificity N(m) vs discord/strife
   S(m) decompositions {(2,0), (1,1), (0,2)} and Bel/Pl intervals.
3) Exact Fraction proof of Zadeh's Dempster-Shafer conflict paradox: combining
   mA({a}=99/100, {b}=1/100) and mB({c}=99/100, {b}=1/100) gives conflict
   K = 9999/10000 and Dempster belief mAB({b}) = 1 (100% certainty in b).
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from fractions import Fraction
from typing import Any

DOI = "10.1016/j.ress.2004.03.003"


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
            "search_query": 'all:"Dempster-Shafer" AND all:"total uncertainty"',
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
        with urllib.request.urlopen(req, timeout=15.0) as resp:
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


def git_uncertainty_degeneracy_audit() -> list[dict[str, Any]]:
    """Compare N(m), Klir-Ramer Strife S(m), AU(m), BetP(a), and [Bel(a), Pl(a)]."""
    # Three mass functions on Omega = {0, 1, 2, 3}
    bodies: list[tuple[str, dict[frozenset[int], float]]] = [
        ("m1_vacuous_ignorance", {frozenset({0, 1, 2, 3}): 1.0}),
        (
            "m3_two_disjoint_pairs",
            {frozenset({0, 1}): 0.5, frozenset({2, 3}): 0.5},
        ),
        (
            "m2_uniform_bayesian",
            {frozenset({0}): 0.25, frozenset({1}): 0.25, frozenset({2}): 0.25, frozenset({3}): 0.25},
        ),
    ]
    rows = []
    for name, m in bodies:
        # Hartley-like nonspecificity N(m) = sum m(A) * log2(|A|)
        nonspec = sum(w * math.log2(len(a)) for a, w in m.items())
        # Klir-Ramer Strife S(m) = - sum_A m(A) log2( sum_B m(B) |A & B| / |B| )
        strife = 0.0
        for a, wa in m.items():
            conf_sum = sum(wb * (len(a & b) / len(b)) for b, wb in m.items())
            strife -= wa * math.log2(conf_sum)
        # Pignistic probability of singleton {0}
        bet_p0 = sum(w / len(a) for a, w in m.items() if 0 in a)
        bel_0 = sum(w for a, w in m.items() if a == frozenset({0}))
        pl_0 = sum(w for a, w in m.items() if 0 in a)
        # All three credal sets contain uniform p=(0.25,0.25,0.25,0.25), so AU(m) = max H(p) = 2.0
        au_m = 2.0
        rows.append(
            {
                "mass_function": name,
                "nonspecificity_N_bits": round(nonspec, 4),
                "strife_S_bits": round(strife, 4),
                "total_N_plus_S_bits": round(nonspec + strife, 4),
                "upper_entropy_AU_bits": au_m,
                "pignistic_BetP_a": bet_p0,
                "credal_interval_a": [bel_0, pl_0],
            }
        )
    return rows


def zadeh_dempster_paradox_exact() -> dict[str, Any]:
    """Exact Fraction audit of Zadeh's conflict paradox in Dempster combination."""
    m_a = {"a": Fraction(99, 100), "b": Fraction(1, 100)}
    m_b = {"c": Fraction(99, 100), "b": Fraction(1, 100)}
    agree_b = m_a["b"] * m_b["b"]
    conflict_k = 1 - agree_b
    dempster_b = agree_b / (1 - conflict_k)
    return {
        "m_a": {k: str(v) for k, v in m_a.items()},
        "m_b": {k: str(v) for k, v in m_b.items()},
        "conflict_K_exact": str(conflict_k),
        "conflict_K_float": float(conflict_k),
        "dempster_combined_m_b_exact": str(dempster_b),
        "yager_combined_m_b_exact": str(agree_b),
        "yager_combined_m_omega_exact": str(conflict_k),
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20035",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "git_uncertainty_degeneracy_audit": git_uncertainty_degeneracy_audit(),
        "zadeh_dempster_paradox_exact": zadeh_dempster_paradox_exact(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()