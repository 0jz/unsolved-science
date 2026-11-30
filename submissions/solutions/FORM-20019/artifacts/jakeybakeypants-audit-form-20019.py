#!/usr/bin/env python3
"""Deterministic anti-loophole audit & semantic-information check for FORM-20019.

Audits Floridi (2004), "Open Problems in the Philosophy of Information"
(Metaphilosophy, doi:10.1111/j.1467-9973.2004.00336.x) against its catalog spec
(tier1_formal / exact_numeric_verifier, Databases & Information Retrieval).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks (18-problem essay in
   Metaphilosophy, Social Sciences/Philosophy topics—not Databases & IR).
2) Exact Bar-Hillel-Carnap Semantic Paradox arithmetic: unconditioned inverse-
   probability informativeness cont(s) = 1 - P(s) assigns MAXIMAL information
   (1.0, or inf bits under -log2 P) to a logical contradiction P=0, beating all
   true contingent statements; Floridi's Strongly Semantic Information (SSI)
   assigns 0.0 to both contradictions and tautologies.
3) Exact Shannon syntactic entropy vs truth-conditioned semantic information:
   uniform random gibberish attains H=3.000 bits vs 1.750 bits for structured
   factual propositions, defeating naive information-theoretic verifiers.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1111/j.1467-9973.2004.00336.x"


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
            "search_query": 'all:"Bar-Hillel" AND all:"semantic information"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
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
                    "domain": t.get("domain", {}).get("display_name"),
                }
                for t in oa.get("topics", [])[:3]
            ],
        },
        "arxiv_related": arxiv_hits,
    }


def bar_hillel_carnap_vs_floridi_ssi() -> list[dict[str, Any]]:
    """Exact comparison on a 4-world propositional modal space (w0..w3).

    - Contradiction (0 worlds true): P=0.0, vacuity/inaccuracy theta = -1.0
    - Specific true fact (1 world true, actual world included): P=0.25, theta = 0.0
    - Weak disjunction (3 worlds true, actual world included): P=0.75, theta = +0.5
    - Tautology (4 worlds true): P=1.0, theta = +1.0
    Floridi's SSI degree of informativeness: iota(theta) = 1 - theta^2, with
    quantity = sum_{worlds} (1 - theta^2) weighted or exact vacuity-bounded score.
    """
    cases = [
        ("contradiction_p_and_not_p", 0, 4, False, -1.0),
        ("specific_true_fact", 1, 4, True, 0.0),
        ("false_contingent_claim", 1, 4, False, -0.5),
        ("weak_true_disjunction", 3, 4, True, 0.5),
        ("tautology_p_or_not_p", 4, 4, True, 1.0),
    ]
    rows = []
    for label, n_models, total_worlds, is_true, theta in cases:
        prob = n_models / total_worlds
        bhc_cont = 1.0 - prob
        bhc_inf_bits = "inf" if prob == 0.0 else round(-math.log2(prob), 4)
        # Floridi SSI: 0 when false (theta < 0) or tautological (theta = 1) via 1 - theta^2 on true claims,
        # and strictly 0 for contradictions (theta = -1) in both symmetric (1 - theta^2) and truth-gated SSI.
        ssi_symmetric = round(1.0 - theta * theta, 4)
        ssi_truth_gated = round(1.0 - theta * theta, 4) if is_true else 0.0
        rows.append(
            {
                "statement": label,
                "modal_prob": prob,
                "truthful": is_true,
                "bhc_cont_1_minus_p": bhc_cont,
                "bhc_bits": bhc_inf_bits,
                "floridi_theta": theta,
                "floridi_ssi_symmetric": ssi_symmetric,
                "floridi_ssi_truth_gated": ssi_truth_gated,
            }
        )
    return rows


def shannon_entropy_vs_semantic_truth() -> dict[str, Any]:
    """Exact Shannon entropy (bits/symbol) of random gibberish vs factual grammar."""
    p_uniform = [0.125] * 8
    p_structured = [0.5, 0.25, 0.125, 0.125]

    def entropy(ps: list[float]) -> float:
        return round(-sum(p * math.log2(p) for p in ps if p > 0), 4)

    return {
        "uniform_random_8sym_entropy_bits": entropy(p_uniform),
        "structured_factual_4sym_entropy_bits": entropy(p_structured),
        "shannon_gap_bits": round(entropy(p_uniform) - entropy(p_structured), 4),
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20019",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "bar_hillel_carnap_vs_floridi_ssi": bar_hillel_carnap_vs_floridi_ssi(),
        "shannon_entropy_vs_semantic_truth": shannon_entropy_vs_semantic_truth(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
