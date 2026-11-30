#!/usr/bin/env python3
"""Spec audit & deterministic benchmark-loophole check for FORM-20113.

Paper: Raj Reddy, "Three open problems in AI", Journal of the ACM 50(1):83-86
(2003), doi:10.1145/602382.602407 (closed OA).

Queries Crossref, OpenAlex, and Semantic Scholar (stdlib only) to expose the
closed-access 3-in-1 grand-challenge essay, ACM UI-boilerplate abstract scrape,
and tier1_formal / exact_numeric_verifier impossibility, and demonstrates how
an unpinned reading-comprehension benchmark is trivially gamed without splits.
"""

from __future__ import annotations

import json
import urllib.request

DOI = "10.1145/602382.602407"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / Semantic Scholar) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa.get("abstract_inverted_index") or {}
    words = {p: w for w, pos in inv.items() for p in pos}
    oa_abs = " ".join(words[k] for k in sorted(words))
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(
        f"https://api.openalex.org/works?filter=cites:{oa_id}&sort=cited_by_count:desc&per-page=5"
    )
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')} | "
          f"acm_ui_boilerplate_in_abstract={'Please log in to your account' in oa_abs}")
    print("Top citing empirical AI papers:")
    for w in cites.get("results", [])[:3]:
        print(f"  - [{w.get('publication_year')}] {w.get('title')}")

    s2 = fetch_json(
        f"https://api.semanticscholar.org/graph/v1/paper/DOI:{DOI}?fields=title,isOpenAccess,tldr"
    )
    print(f"Semantic Scholar isOpenAccess={s2.get('isOpenAccess')} | "
          f"tldr={(s2.get('tldr') or {}).get('text')}")


def audit_benchmark_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC EMPIRICAL-BENCHMARK LOOPHOLE CHECK ===")
    # Without a held-out split, pinned dataset, or memorization guard, a lookup
    # table achieves 1.00 accuracy on any fixed QA set while failing 0.00 on unseen splits,
    # and 4-way MCQ random guessing has floor 0.25.
    train_qa = [("q1", "A"), ("q2", "C"), ("q3", "B"), ("q4", "D")]
    test_qa = [("q5", "B"), ("q6", "A"), ("q7", "D"), ("q8", "C")]
    lookup = dict(train_qa)
    train_acc = sum(lookup.get(q) == ans for q, ans in train_qa) / len(train_qa)
    test_acc = sum(lookup.get(q) == ans for q, ans in test_qa) / len(test_qa)
    chance_4way = 1.0 / 4.0
    print(f"Lookup-table memorization: train_acc={train_acc:.2f} vs unseen_test_acc={test_acc:.2f} "
          f"(4-way MCQ chance floor={chance_4way:.2f}).")
    print("Conclusion: Empirical AI reading/understanding challenges are incompatible with "
          "tier1_formal (Lean 4 / Coq) and exact_numeric_verifier ('zero approximation').")


if __name__ == "__main__":
    audit_literature()
    audit_benchmark_loopholes()
