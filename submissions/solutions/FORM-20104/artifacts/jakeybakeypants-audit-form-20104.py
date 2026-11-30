#!/usr/bin/env python3
"""Spec audit & deterministic loophole checks for FORM-20104.

Paper: Eric Filiol, Marko Helenius, and Stefano Zanero, "Open Problems in
Computer Virology", Journal in Computer Virology 1(3-4):55-66 (2006),
doi:10.1007/s11416-005-0008-3 (Green OA: hdl:11311/553365).

Queries Crossref, OpenAlex, and arXiv (stdlib only) and runs deterministic
checks exposing survey-umbrella, Zuo-Zhou superset triviality, and
padding-polymorphism loopholes in FORM-20104.
"""

from __future__ import annotations

import json
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DOI = "10.1007/s11416-005-0008-3"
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
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')}")
    print(f"Crossref citations: {cr.get('is-referenced-by-count')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    topics = [t.get("display_name") for t in oa.get("topics", [])[:3]]
    print(f"OpenAlex ID: {oa['id'].rsplit('/', 1)[-1]} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')}")
    print(f"OpenAlex OA URL: {oa.get('open_access', {}).get('oa_url')}")
    print(f"OpenAlex top topics: {topics}")

    q = urllib.parse.quote('all:"computer virology"')
    xml_data = fetch_text(f"https://export.arxiv.org/api/query?search_query={q}&max_results=5")
    root = ET.fromstring(xml_data)
    ns = {"os": "http://a9.com/-/spec/opensearch/1.1/"}
    total = root.findtext("os:totalResults", default="0", namespaces=ns)
    print(f"arXiv matches for 'computer virology': {total}")


def audit_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC SPECIFICATION LOOPHOLE CHECKS ===")
    # Check A (Sec 2.2, p. 7): Zuo & Zhou ask for a poly-time recursive set C >= I_v
    # with (N \ C) infinite and "C as small as possible". Without formalizing
    # minimality, encoding programs at even indices lets C = 2N hold I_v trivially.
    sample_iv = {2 * k for k in (1, 3, 7, 13, 42)}
    C = {n for n in range(100) if n % 2 == 0}
    complement_size = len(set(range(100)) - C)
    print(f"[Loophole A - Zuo-Zhou superset] I_v <= 2N? {sample_iv.issubset(C)} | "
          f"|N\\C| on [0,100) = {complement_size} (infinite in N) | O(1) parity test.")

    # Check B (Sec 2.4, pp. 8-10): Coding-theoretic polymorphism model.
    # Trivial padding over L=8 bits (fixing 4-bit payload, varying 4-bit NOP tail)
    # gives |C|=16 forms with d_min=1, whereas an even-parity or BCH-like code
    # separates forms; without excluding padding, trivial families pass.
    L = 8
    padding_code = [0b1010_0000 | tail for tail in range(16)]
    min_hamming_pad = min(
        (a ^ b).bit_count()
        for i, a in enumerate(padding_code)
        for b in padding_code[i + 1 :]
    )
    even_parity_code = [x for x in range(1 << L) if x.bit_count() % 2 == 0]
    min_hamming_parity = 2
    print(f"[Loophole B - Polymorphism code distance (L={L})] Trivial NOP-padding: "
          f"|C|={len(padding_code)} < 2^L={1 << L}, d_min={min_hamming_pad}; "
          f"even-parity bound: |C|={len(even_parity_code)}, d_min={min_hamming_parity}.")


if __name__ == "__main__":
    audit_literature()
    audit_loopholes()
