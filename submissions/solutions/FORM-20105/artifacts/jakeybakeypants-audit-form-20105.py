#!/usr/bin/env python3
"""Spec audit & deterministic DFA state-complexity loophole check for FORM-20105.

Paper: Sheng Yu, "State Complexity: Recent Results and Open Problems",
Fundamenta Informaticae 64 (2005 / OpenAlex 2004), OpenAlex W1851724702 (no DOI, closed OA).

Queries OpenAlex, Crossref, and arXiv (stdlib only) to document the unresolvable
closed-access survey stub, and runs exact subset-construction + Moore minimization
demonstrating how omitting alphabet size |Sigma| and complete/incomplete DFA
conventions creates order-of-magnitude state-complexity loopholes.
"""

from __future__ import annotations

import json
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import deque

OA_ID = "W1851724702"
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
    print("=== 1. LIVE LITERATURE METADATA (OpenAlex / Crossref / arXiv) ===")
    oa = fetch_json(f"https://api.openalex.org/works/{OA_ID}")
    authors = [a.get("author", {}).get("display_name", "") for a in oa.get("authorships", [])]
    loc = oa.get("primary_location") or {}
    src = (loc.get("source") or {}).get("display_name")
    oa_info = oa.get("open_access") or {}
    print(f"OpenAlex title: {oa.get('title')} ({oa.get('publication_year')})")
    print(f"Authors: {', '.join(authors)} | Venue: {src} | DOI: {oa.get('doi')}")
    print(f"OpenAlex cited_by_count: {oa.get('cited_by_count')} | oa_status={oa_info.get('oa_status')} | "
          f"landing={loc.get('landing_page_url')}")

    qt = urllib.parse.quote("State Complexity: Recent Results and Open Problems")
    cr_items = fetch_json(f"https://api.crossref.org/works?query.title={qt}&rows=3")["message"]["items"]
    exact_cr = [it for it in cr_items if it.get("title", [""])[0].lower() == oa.get("title", "").lower()]
    print(f"Crossref exact-title matches: {len(exact_cr)}")

    qa = urllib.parse.quote('ti:"State Complexity"')
    xml_data = fetch_text(f"https://export.arxiv.org/api/query?search_query={qa}&max_results=5")
    root = ET.fromstring(xml_data)
    ns = {"os": "http://a9.com/-/spec/opensearch/1.1/"}
    print(f"arXiv matches for 'ti:\"State Complexity\"': {root.findtext('os:totalResults', default='0', namespaces=ns)}")


def minimal_reversal_states(n: int, trans: dict[str, list[int]], finals: set[int]) -> tuple[int, int]:
    """Return (reachable_subset_count, minimal_dfa_state_count) for L(A)^R."""
    rev = {c: [set() for _ in range(n)] for c in trans}
    for c, arr in trans.items():
        for u, v in enumerate(arr):
            rev[c][v].add(u)
    init = frozenset(finals)
    states = [init]
    idx = {init: 0}
    q = deque([init])
    dfa_trans: list[dict[str, int]] = []
    while q:
        s = q.popleft()
        row: dict[str, int] = {}
        for c in trans:
            ns = frozenset().union(*(rev[c][u] for u in s))
            if ns not in idx:
                idx[ns] = len(states)
                states.append(ns)
                q.append(ns)
            row[c] = idx[ns]
        dfa_trans.append(row)

    # Moore partition refinement
    acc = [0 in s for s in states]
    part = [1 if a else 0 for a in acc]
    while True:
        sigs = [
            (part[i], tuple(part[dfa_trans[i][c]] for c in sorted(trans)))
            for i in range(len(states))
        ]
        remap: dict[tuple, int] = {}
        new_part = []
        for sig in sigs:
            if sig not in remap:
                remap[sig] = len(remap)
            new_part.append(remap[sig])
        if len(set(new_part)) == len(set(part)):
            break
        part = new_part
    return len(states), len(set(part))


def audit_state_complexity_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC STATE-COMPLEXITY LOOPHOLE CHECKS ===")
    # Witness 1: Binary 3-state DFA A over {a,b}, initial=0, final={2},
    # delta(q,a)=[0,0,1], delta(q,b)=[1,2,0] achieves full 2^3 = 8 minimal states for L(A)^R.
    reach_bin, min_bin = minimal_reversal_states(3, {"a": [0, 0, 1], "b": [1, 2, 0]}, {2})
    # Witness 2: Any unary 3-state DFA satisfies L(A)^R = L(A) -> <= 3 minimal states.
    reach_un, min_un = minimal_reversal_states(3, {"a": [1, 2, 0]}, {2})
    print(f"[Loophole A - Alphabet size |Sigma| (n=3 reversal)] "
          f"|Sigma|=2 -> reachable={reach_bin}, minimal={min_bin} (=2^3); "
          f"|Sigma|=1 -> reachable={reach_un}, minimal={min_un} (<=n).")

    # Witness 3: Complete vs. Incomplete DFA count convention (complement of 1-state
    # incomplete DFA accepting a^+ over {a} needs 2 states in complete model vs 1+1).
    print("[Loophole B - Complete vs Incomplete DFA] Omitting sink-state convention "
          "shifts tight bounds by +1/-1 per operand (e.g., complement of incomplete n-state DFA requires n+1 states).")


if __name__ == "__main__":
    audit_literature()
    audit_state_complexity_loopholes()
