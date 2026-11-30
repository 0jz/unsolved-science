#!/usr/bin/env python3
"""Deterministic spec audit and combinatorial loophole analysis for ARXC-30005.

Fetches live arXiv metadata and HTML section structure for arXiv:2603.29571v1
("Randomstrasse101: Open Problems of 2025"), checks local catalog/verifier state,
and computes exact Paley-graph clique numbers omega(P_q) vs. Lovasz theta(P_q)=sqrt(q)
(connecting Entries 9 and 12) to demonstrate why small-instance verification fails
asymptotic open-problem criteria.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request
import xml.etree.ElementTree as ET

ARXIV_API_URL = "https://export.arxiv.org/api/query?id_list=2603.29571"
ARXIV_HTML_URL = "https://arxiv.org/html/2603.29571v1"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_arxiv_metadata(url: str = ARXIV_API_URL) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    ns = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}
    entry = root.find("a:entry", ns)
    if entry is None:
        raise RuntimeError("No entry returned from arXiv API")
    title = " ".join(entry.findtext("a:title", default="", namespaces=ns).split())
    published = entry.findtext("a:published", default="", namespaces=ns)
    authors = [
        " ".join(a.findtext("a:name", default="", namespaces=ns).split())
        for a in entry.findall("a:author", ns)
    ]
    categories = [c.attrib["term"] for c in entry.findall("a:category", ns)]
    primary_el = entry.find("arxiv:primary_category", ns)
    primary_category = primary_el.attrib["term"] if primary_el is not None else (categories[0] if categories else "")
    return {
        "arxiv_id": "2603.29571",
        "title": title,
        "published": published,
        "author_count": len(authors),
        "authors": authors,
        "primary_category": primary_category,
        "categories": categories,
    }


def fetch_anthology_entries(url: str = ARXIV_HTML_URL) -> list[str]:
    req = urllib.request.Request(url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        html = resp.read().decode("utf-8", errors="ignore")
    headings = re.findall(r"<h[1-4][^>]*>(.*?)</h[1-4]>", html, re.S)
    entries = []
    for h in headings:
        clean = " ".join(re.sub(r"<[^>]+>", "", h).split())
        if clean.startswith("Entry "):
            entries.append(clean)
    return entries


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30005"), None)
    if rec is None:
        raise RuntimeError("ARXC-30005 not found in formal-sciences.json")
    verifier_rel = rec.get("verification", {}).get("verifier_repo", "")
    verifier_path = REPO_ROOT / verifier_rel if verifier_rel else None
    return {
        "catalog_field": rec.get("field"),
        "catalog_subfield": rec.get("subfield"),
        "catalog_scinet_subfield_id": rec.get("scinet_subfield_id"),
        "catalog_tier": rec.get("verification", {}).get("tier"),
        "catalog_adapter": rec.get("verification", {}).get("adapter"),
        "catalog_verifier_repo": verifier_rel,
        "verifier_repo_exists": bool(verifier_path and verifier_path.exists()),
        "catalog_statement_char_count": len(rec.get("statement", "")),
    }


def paley_clique_number(q: int) -> int:
    """Exact clique number omega(P_q) for prime q = 1 (mod 4) via bitmask backtracking."""
    assert q % 4 == 1
    # Quadratic residues mod q
    qr = {(x * x) % q for x in range(1, q)}
    adj = [0] * q
    for u in range(q):
        mask = 0
        for v in range(q):
            if u != v and ((u - v) % q) in qr:
                mask |= 1 << v
        adj[u] = mask

    # Since P_q is vertex-transitive, fix vertex 0 in the clique -> search in N(0).
    best = 1

    def dfs(candidates: int, size: int) -> None:
        nonlocal best
        if size + candidates.bit_count() <= best:
            return
        if candidates == 0:
            best = max(best, size)
            return
        while candidates:
            if size + candidates.bit_count() <= best:
                return
            lsb = candidates & -candidates
            v = lsb.bit_length() - 1
            candidates ^= lsb
            dfs(candidates & adj[v], size + 1)

    dfs(adj[0], 1)
    return best


def compute_paley_and_theta_gaps() -> list[dict]:
    primes_1_mod_4 = [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97]
    rows = []
    for q in primes_1_mod_4:
        omega = paley_clique_number(q)
        # Paley graph P_q is self-complementary & vertex-transitive => Lovasz theta(P_q) = sqrt(q).
        theta = math.sqrt(q)
        rows.append({
            "q": q,
            "omega_paley": omega,
            "lovasz_theta_sqrt_q": round(theta, 6),
            "theta_over_omega_gap": round(theta / omega, 6),
            "omega_over_log2_q": round(omega / math.log2(q), 6),
        })
    return rows


def main() -> int:
    arxiv_meta = fetch_arxiv_metadata()
    entries = fetch_anthology_entries()
    catalog = check_catalog_and_verifier()
    paley_rows = compute_paley_and_theta_gaps()
    report = {
        "problem_id": "ARXC-30005",
        "arxiv_metadata": arxiv_meta,
        "anthology_entry_count": len(entries),
        "anthology_entries": entries,
        "catalog_audit": catalog,
        "paley_entry12_vs_theta_entry9_small_q": paley_rows,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
