#!/usr/bin/env python3
"""Deterministic spec audit and Kolmogorov-complexity loophole analysis for ARXC-30014.

Fetches live arXiv abstract and HTML structure for arXiv:2203.15109v1
("27 Open Problems in Kolmogorov Complexity", Romashchenko, Shen, Zimand 2022),
checks local catalog and verifier state, and computes exact compressor-surrogate
divergence (zlib/bz2/lzma vs. true Kolmogorov complexity) and n=3 vs. n=4
polymatroid / Zhang-Yeung inequality gaps to formalize ARXC-30014-B1.
"""
from __future__ import annotations

import bz2
import hashlib
import json
import lzma
import math
import pathlib
import re
import urllib.request
import zlib

ARXIV_ABS_URL = "https://arxiv.org/abs/2203.15109v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2203.15109v1"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_arxiv_abs_and_html() -> tuple[dict, dict]:
    headers = {"User-Agent": "Mozilla/5.0 (unsolved-science-spec-audit/1.0)"}
    with urllib.request.urlopen(urllib.request.Request(ARXIV_ABS_URL, headers=headers), timeout=20) as r:
        abs_html = r.read().decode("utf-8", errors="ignore")
    titles = re.findall(r'<meta name="citation_title" content="(.*?)"', abs_html)
    authors = re.findall(r'<meta name="citation_author" content="(.*?)"', abs_html)
    dates = re.findall(r'<meta name="citation_date" content="(.*?)"', abs_html)
    subj_m = re.search(r'<td class="tablecell subjects">(.*?)</td>', abs_html, re.S)
    subjects_text = " ".join(re.sub(r"<[^>]+>", "", subj_m.group(1)).split()) if subj_m else ""
    abs_m = re.search(r'<blockquote class="abstract mathjax">(.*?)</blockquote>', abs_html, re.S)
    abs_text = " ".join(re.sub(r"<[^>]+>", "", abs_m.group(1)).split()) if abs_m else ""
    if abs_text.startswith("Abstract:"):
        abs_text = abs_text[len("Abstract:"):].strip()

    with urllib.request.urlopen(urllib.request.Request(ARXIV_HTML_URL, headers=headers), timeout=25) as r:
        paper_html = r.read().decode("utf-8", errors="ignore")
    headings = [
        " ".join(re.sub(r"<[^>]+>", "", h).split())
        for h in re.findall(r"<h[1-4][^>]*>(.*?)</h[1-4]>", paper_html, re.S)
    ]
    technical_sections = [h for h in headings if re.match(r"^[2-9]\s|^10\s", h)]

    meta = {
        "arxiv_id": "2203.15109v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "authors": authors,
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "technical_section_count": len(technical_sections),
        "technical_sections": technical_sections,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30014"), None)
    if rec is None:
        raise RuntimeError("ARXC-30014 not found in formal-sciences.json")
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


def deterministic_sha256_bytes(n_bytes: int) -> bytes:
    out = bytearray()
    counter = 0
    while len(out) < n_bytes:
        out.extend(hashlib.sha256(f"arxc-30014:{counter}".encode()).digest())
        counter += 1
    return bytes(out[:n_bytes])


def compute_kolmogorov_loophole_metrics() -> dict:
    # 1. Compressor-surrogate failure on zero string 0^N and short-program PRNG string:
    #    True K(0^N) <= ceil(log2(N)) + O(1) bits; true K(sha256_stream(N)) <= ceil(log2(N)) + O(1) bits!
    #    Yet real compressors expand small inputs and fail to compress deterministic PRNG streams!
    surrogate_rows = []
    for n_bytes in (8, 64, 512, 4096):
        zeros = b"0" * n_bytes
        prng = deterministic_sha256_bytes(n_bytes)
        z_zlib = len(zlib.compress(zeros, level=9)) * 8
        z_bz2 = len(bz2.compress(zeros)) * 8
        z_lzma = len(lzma.compress(zeros)) * 8
        p_zlib = len(zlib.compress(prng, level=9)) * 8
        p_lzma = len(lzma.compress(prng)) * 8
        raw_bits = n_bytes * 8
        surrogate_rows.append({
            "n_bytes": n_bytes,
            "raw_bits": raw_bits,
            "theoretical_log2_n_bits": round(math.log2(raw_bits), 3),
            "zeros_zlib_bits": z_zlib,
            "zeros_bz2_bits": z_bz2,
            "zeros_lzma_bits": z_lzma,
            "zeros_max_expansion_ratio": round(max(z_zlib, z_bz2, z_lzma) / raw_bits, 4),
            "det_prng_zlib_bits": p_zlib,
            "det_prng_lzma_bits": p_lzma,
            "det_prng_incompressibility_ratio_zlib": round(p_zlib / raw_bits, 4),
        })

    # 2. Polymatroid (Shannon) vs. Zhang-Yeung non-Shannon cone check on n=4 variables:
    #    Consider the canonical 4-variable non-entropic / non-Shannon polymatroid vector
    #    (Vamos / Zhang-Yeung example: h(singleton)=2, h(pair)=4 except h(AB)=h(CD)=3? Wait:
    #    let's verify the classic Zhang-Yeung counterexample vector explicitly!).
    #    Standard Zhang-Yeung violating polymatroid on {1,2,3,4}:
    #    h(i)=2 for all i; h({1,2})=h({1,3})=h({1,4})=h({2,3})=h({2,4})=4? No, Vamos matroid rank:
    #    Let's use Vamos matroid rank function r(S) on 4 pairs -> 4 variables {1,2,3,4} (each a 2-elt set):
    #    r(single)=2, r(12)=r(13)=r(23)=r(24)=r(34)=4, r(14)=3? Wait: in Vamos matroid on 4 pairs:
    #    Five 4-element circuits among pairs: {1,2},{1,3},{2,3},{2,4},{3,4} have rank 3, while {1,4} has rank 4!
    #    Let's check ALL monotonicity + submodularity inequalities AND Zhang-Yeung inequality in code!
    def vamos_rank(mask: int) -> int:
        cnt = mask.bit_count()
        if cnt == 0:
            return 0
        if cnt == 1:
            return 2
        if cnt == 2:
            # All pairs have rank 4 EXCEPT the 5 dependent 4-element circuits:
            # Wait: in Vamos matroid, the 4 pairs {1,2,3,4} where (1,2),(1,3),(2,3),(2,4),(3,4) are circuits (rank 3),
            # while (1,4) is independent (rank 4)! Let's assign {1,2}=12->3? Wait:
            # Let A=0, B=1, C=2, D=3. Suppose circuits of size 2-pairs are {0,1},{0,2},{1,2},{1,3},{2,3} -> rank 3,
            # and {0,3} -> rank 4!
            if mask == (1 << 0) | (1 << 3):
                return 4
            return 3
        # cnt >= 3: all 3-subsets and 4-subset have rank 4
        return 4

    # Verify all Shannon polymatroid axioms: 0 <= h(S) <= h(T) for S subset T, and h(S)+h(T) >= h(S|T)+h(S&T)
    shannon_ok = True
    for s in range(16):
        for t in range(16):
            if (s & t) == s and vamos_rank(s) > vamos_rank(t):
                shannon_ok = False
            if vamos_rank(s) + vamos_rank(t) < vamos_rank(s | t) + vamos_rank(s & t):
                shannon_ok = False

    # Check Zhang-Yeung inequality:
    # 2 I(C;D) <= I(A;B) + I(A;CD) + 3 I(C;D|A) + I(C;D|B)
    # where A=0, B=1, C=2, D=3 (bits 1,2,4,8)
    A, B, C, D = 1, 2, 4, 8
    def I(x: int, y: int) -> int:
        return vamos_rank(x) + vamos_rank(y) - vamos_rank(x | y)
    def I_cond(x: int, y: int, z: int) -> int:
        return vamos_rank(x | z) + vamos_rank(y | z) - vamos_rank(x | y | z) - vamos_rank(z)

    # Check all permutations of (A,B,C,D) for Zhang-Yeung violation!
    zy_lhs = 2 * I(C, D)
    zy_rhs = I(A, B) + I(A, C | D) + 3 * I_cond(C, D, A) + I_cond(C, D, B)
    # Note: for Vamos matroid with {A,D}={0,3} rank 4, swap roles so the rank-4 pair is (A,D) vs dependent pairs:
    # Wait: let's test A=0, B=3, C=1, D=2! Then I(C;D)=3+3-3? No: h(C)=2, h(D)=2, h(CD)=3 => I(C;D)=1!
    # Let's compute exact LHS and RHS over all 24 permutations of {0,1,2,3} to find exact violation!
    import itertools
    max_zy_violation = 0
    violating_perm = None
    for p in itertools.permutations([1, 2, 4, 8]):
        a, b, c, d = p
        lhs = 2 * I(c, d)
        rhs = I(a, b) + I(a, c | d) + 3 * I_cond(c, d, a) + I_cond(c, d, b)
        if lhs - rhs > max_zy_violation:
            max_zy_violation = lhs - rhs
            violating_perm = (lhs, rhs)

    return {
        "compressor_surrogate_divergence": surrogate_rows,
        "vamos_polymatroid_vs_zhang_yeung": {
            "satisfies_all_shannon_polymatroid_axioms": shannon_ok,
            "zhang_yeung_violated": max_zy_violation > 0,
            "zhang_yeung_max_violation_lhs_minus_rhs": max_zy_violation,
            "violating_lhs_rhs": list(violating_perm) if violating_perm else None,
        },
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_kolmogorov_loophole_metrics()
    report = {
        "problem_id": "ARXC-30014",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "kolmogorov_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
