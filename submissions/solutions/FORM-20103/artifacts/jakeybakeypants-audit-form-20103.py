#!/usr/bin/env python3
"""Spec audit & deterministic loophole check for FORM-20103.

Paper: Gordana Dodig Crnkovic & Wolfgang Hofkirchner, "Floridi's 'Open Problems
in Philosophy of Information', Ten Years Later", Information 2(2):327-359 (2011),
doi:10.3390/info2020327.

Queries Crossref, OpenAlex, and arXiv (stdlib only) to expose the survey-paper /
18-in-1 umbrella / taxonomy-mismatch loopholes, and runs a deterministic
quantitative check showing how leaving the information-definition problem
unspecified yields conflicting outputs across standard semantic-information
measures (Bar-Hillel-Carnap vs. Floridi TSSI vs. Shannon).
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DOI = "10.3390/info2020327"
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
    print(f"Abstract mentions 18 open problems: {'eighteen open problems' in abstract.lower()}")
    print(f"Abstract confirms review/survey nature: {'review' in abstract.lower()}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    topics = [t.get("display_name") for t in oa.get("topics", [])[:3]]
    print(f"OpenAlex ID: {oa['id'].rsplit('/', 1)[-1]} | type={oa.get('type')} | "
          f"cited_by_count={oa.get('cited_by_count')} | oa_status={oa.get('open_access', {}).get('oa_status')}")
    print(f"OpenAlex top topics: {topics}")

    q = urllib.parse.quote('all:"Philosophy of Information" AND all:Floridi')
    xml_data = fetch_text(f"https://export.arxiv.org/api/query?search_query={q}&max_results=5")
    root = ET.fromstring(xml_data)
    ns = {"os": "http://a9.com/-/spec/opensearch/1.1/"}
    total = root.findtext("os:totalResults", default="0", namespaces=ns)
    print(f"arXiv matches for 'Philosophy of Information AND Floridi': {total}")


def audit_semantic_information_loophole() -> None:
    print("\n=== 2. DETERMINISTIC FORMALIZATION-CHOICE LOOPHOLE CHECK ===")
    # Under Problem 1-2 of Floridi's 18-problem program (Information definition &
    # Bar-Hillel-Carnap Paradox), candidate quantitative measures assign radically
    # different values to the same test cases (contradiction p_bot with P=0,
    # tautology p_top with P=1, contingent p_half with P=0.5).
    cases = [
        ("contradiction (P=0.0)", 0.0, -1.0),
        ("contingent_true (P=0.5)", 0.5, 0.5),
        ("tautology (P=1.0)", 1.0, 1.0),
    ]
    for label, prob, theta_tssi in cases:
        bhc_cont = 1.0 - prob
        bhc_inf = math.inf if prob == 0.0 else -math.log2(prob)
        tssi_iota = 1.0 - theta_tssi ** 2
        print(f"  {label:24s} -> BHC_cont={bhc_cont:.2f}, BHC_inf={bhc_inf:.4f}, Floridi_TSSI_iota={tssi_iota:.2f}")
    print("Loophole summary: 18 distinct philosophical questions with no formal model fixed; "
          "contradiction maximizes BHC (1.0 / inf) while minimizing Floridi TSSI (0.0).")


if __name__ == "__main__":
    audit_literature()
    audit_semantic_information_loophole()
