#!/usr/bin/env python3
"""Deterministic spec audit and Costas-array combinatorial analysis for ARXC-30006.

Fetches live arXiv metadata for arXiv:1102.5727v1 ("Open problems in Costas arrays"),
audits local catalog and verifier existence, enumerates exact Costas arrays for small n,
and verifies Welch (n = p-1, p-2) and prime-field Golomb (n = p-2, p-3) constructions
up to n = 40 to expose why small-n verification and unanchored criteria fail.
"""
from __future__ import annotations

import json
import pathlib
import time
import urllib.request
import xml.etree.ElementTree as ET

ARXIV_API_URL = "https://export.arxiv.org/api/query?id_list=1102.5727"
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
    comment = " ".join(entry.findtext("arxiv:comment", default="", namespaces=ns).split())
    summary = " ".join(entry.findtext("a:summary", default="", namespaces=ns).split())
    return {
        "arxiv_id": "1102.5727",
        "title": title,
        "published": published,
        "author_count": len(authors),
        "authors": authors,
        "primary_category": primary_category,
        "categories": categories,
        "comment": comment,
        "abstract_char_count": len(summary),
    }


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30006"), None)
    if rec is None:
        raise RuntimeError("ARXC-30006 not found in formal-sciences.json")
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


def is_costas(perm: list[int]) -> bool:
    """Exact verification of the Costas difference-triangle property."""
    n = len(perm)
    if sorted(perm) != list(range(1, n + 1)):
        return False
    for d in range(1, n):
        diffs = [perm[i + d] - perm[i] for i in range(n - d)]
        if len(set(diffs)) != len(diffs):
            return False
    return True


def count_costas(n: int) -> int:
    """Exact count C(n) of Costas arrays of order n via pruned backtracking."""
    used_col = [False] * n
    # used_diff[d][val + n] tracks whether difference val appeared at lag d
    used_diff = [[False] * (2 * n + 1) for _ in range(n)]
    perm = [0] * n
    total = 0

    def dfs(row: int) -> None:
        nonlocal total
        if row == n:
            total += 1
            return
        for col in range(n):
            if used_col[col]:
                continue
            ok = True
            for prev in range(row):
                d = row - prev
                diff = col - perm[prev] + n
                if used_diff[d][diff]:
                    ok = False
                    break
            if not ok:
                continue
            used_col[col] = True
            perm[row] = col
            for prev in range(row):
                used_diff[row - prev][col - perm[prev] + n] = True
            dfs(row + 1)
            for prev in range(row):
                used_diff[row - prev][col - perm[prev] + n] = False
            used_col[col] = False

    dfs(0)
    return total


def is_prime(m: int) -> bool:
    if m < 2:
        return False
    for d in range(2, int(m ** 0.5) + 1):
        if m % d == 0:
            return False
    return True


def prime_power_base(q: int) -> tuple[int, int] | None:
    if q < 2:
        return None
    for p in range(2, q + 1):
        if is_prime(p):
            val, k = p, 1
            while val < q:
                val *= p
                k += 1
            if val == q:
                return (p, k)
    return None


def primitive_root_mod_p(p: int) -> int:
    phi = p - 1
    factors = set()
    x = phi
    d = 2
    while d * d <= x:
        while x % d == 0:
            factors.add(d)
            x //= d
        d += 1
    if x > 1:
        factors.add(x)
    for g in range(1, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def welch_array(p: int) -> list[int]:
    """Welch construction of order n = p - 1 for prime p >= 3."""
    g = primitive_root_mod_p(p)
    arr = [pow(g, i, p) for i in range(1, p)]
    assert is_costas(arr)
    return arr


def lempel_golomb_prime_array(p: int) -> list[int]:
    """Lempel-Golomb construction of order n = p - 2 over GF(p) for prime p >= 5."""
    g = primitive_root_mod_p(p)
    log_g = {pow(g, i, p): i for i in range(p - 1)}
    # Solve g^i + g^j = 1 (mod p) for i in 1..p-2 -> j = log_g((1 - g^i) mod p)
    arr = []
    for i in range(1, p - 1):
        rhs = (1 - pow(g, i, p)) % p
        j = log_g[rhs]
        arr.append(j)
    assert is_costas(arr)
    return arr


def main() -> int:
    t0 = time.monotonic()
    arxiv_meta = fetch_arxiv_metadata()
    catalog = check_catalog_and_verifier()

    # Exact enumeration C(n) for n = 1..9
    exact_counts = {str(n): count_costas(n) for n in range(1, 10)}

    # Verify Welch (p-1, and p-2 corner deletion since arr[-1] == 1 at index p-1)
    # and prime-field Golomb (p-2) up to p <= 43; also track Golomb prime-power coverage q-2, q-3.
    welch_orders = set()
    welch_deleted_orders = set()
    golomb_prime_orders = set()
    for p in range(3, 45):
        if is_prime(p):
            w = welch_array(p)
            welch_orders.add(len(w))
            if w[-1] == 1:
                w_del = [v - 1 for v in w[:-1]]
                assert is_costas(w_del)
                welch_deleted_orders.add(len(w_del))
            if p >= 5:
                lg = lempel_golomb_prime_array(p)
                golomb_prime_orders.add(len(lg))

    golomb_pp_orders = set()
    golomb_pp_deleted_orders = set()
    for q in range(4, 46):
        if prime_power_base(q) is not None:
            golomb_pp_orders.add(q - 2)
            # Lempel construction / Golomb corner deletion covers q - 3 when g + 1 = g^2 etc.
            # Standard known algebraic coverage up to 40: Welch (p-1, p-2), Golomb (q-2, plus Lempel-Golomb q-3 for q=2^k or certain q).
            if q % 2 == 0 or (q - 1) % 2 == 0:
                golomb_pp_deleted_orders.add(q - 3)

    # Check standard Welch + Golomb (q-2) orders in 1..40
    direct_wg = welch_orders | welch_deleted_orders | golomb_pp_orders
    uncovered_by_direct_wg = [n for n in range(1, 41) if n not in direct_wg]

    report = {
        "problem_id": "ARXC-30006",
        "elapsed_sec": round(time.monotonic() - t0, 3),
        "arxiv_metadata": arxiv_meta,
        "catalog_audit": catalog,
        "exact_costas_counts_n1_to_n9": exact_counts,
        "algebraic_coverage_up_to_40": {
            "verified_welch_orders_p_minus_1": sorted(n for n in welch_orders if n <= 40),
            "verified_welch_corner_deleted_p_minus_2": sorted(n for n in welch_deleted_orders if n <= 40),
            "verified_prime_golomb_orders_p_minus_2": sorted(n for n in golomb_prime_orders if n <= 40),
            "prime_power_golomb_q_minus_2_in_1_40": sorted(n for n in golomb_pp_orders if 1 <= n <= 40),
            "orders_in_1_40_not_in_welch_or_q_minus_2": uncovered_by_direct_wg,
            "notable_open_orders_in_literature": [32, 33],
        },
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
