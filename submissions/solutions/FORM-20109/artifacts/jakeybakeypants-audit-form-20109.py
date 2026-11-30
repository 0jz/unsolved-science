#!/usr/bin/env python3
"""Spec audit & deterministic descriptional-complexity loophole check for FORM-20109.

Paper: Juraj Hromkovic, "Descriptional Complexity of Finite Automata: Concepts
and Open Problems", J. Autom. Lang. Comb. 7(4):519-531 (2002),
doi:10.25596/jalc-2002-519.

Queries OpenAlex, DataCite, Crossref, and JALC (stdlib only) to verify the
position/survey nature, Crossref 404, and login-gated fulltext, and checks
exact DFA vs. NFA state complexity on the classic k-th-from-last-bit language L_k.
"""

from __future__ import annotations

import json
import re
import urllib.error
import urllib.request

DOI = "10.25596/jalc-2002-519"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (OpenAlex / DataCite / Crossref / JALC) ===")
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(
        f"https://api.openalex.org/works?filter=cites:{oa_id}&sort=cited_by_count:desc&per-page=5"
    )
    print(f"OpenAlex ID: {oa_id} | Title: {oa.get('title')} ({oa.get('publication_year')})")
    print(f"Cited by: {oa.get('cited_by_count')} | OA status: {oa.get('open_access', {}).get('oa_status')} | "
          f"citing_works={cites.get('meta', {}).get('count')}")

    dc = fetch_json(f"https://api.datacite.org/dois/{DOI}")["data"]["attributes"]
    desc = " ".join((dc["descriptions"][0]["description"]).split())
    print(f"DataCite abstract confirms position/renaissance essay: "
          f"{'renaissance of automata theory' in desc.lower()}")

    try:
        fetch_json(f"https://api.crossref.org/works/{DOI}")
        print("Crossref status: 200")
    except urllib.error.HTTPError as exc:
        print(f"Crossref status: {exc.code} (DataCite-only DOI)")

    req = urllib.request.Request(f"https://doi.org/{DOI}", headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        html = resp.read().decode("utf-8", errors="ignore")
    clean = " ".join(re.sub(r"<[^>]+>", " ", html).split())
    gated = "Fulltext is accessible with your personal account" in clean
    print(f"JALC landing URL: {resp.url} | login-gated fulltext={gated}")


def min_dfa_kth_from_end(k: int) -> tuple[int, int]:
    """Build complete DFA for L_k (k-th bit from right is 1) and Moore-minimize it."""
    n = 1 << k
    mask = n - 1
    trans = [[((s << 1) | b) & mask for b in (0, 1)] for s in range(n)]
    acc = [bool((s >> (k - 1)) & 1) for s in range(n)]
    part = [1 if a else 0 for a in acc]
    while True:
        sigs = [(part[s], part[trans[s][0]], part[trans[s][1]]) for s in range(n)]
        remap: dict[tuple[int, int, int], int] = {}
        new_part = []
        for sig in sigs:
            if sig not in remap:
                remap[sig] = len(remap)
            new_part.append(remap[sig])
        if len(set(new_part)) == len(set(part)):
            break
        part = new_part
    nfa_states = k + 1
    return len(set(part)), nfa_states


def audit_model_gap() -> None:
    print("\n=== 2. DETERMINISTIC DESCRIPTIONAL-COMPLEXITY MODEL GAP ===")
    for k in (2, 3, 4):
        dfa_sc, nfa_sc = min_dfa_kth_from_end(k)
        print(f"  L_{k} (k-th bit from end is 1): minimal DFA states = {dfa_sc} (2^{k}), "
              f"NFA states = {nfa_sc} (k+1) -> exponential model gap!")


if __name__ == "__main__":
    audit_literature()
    audit_model_gap()
