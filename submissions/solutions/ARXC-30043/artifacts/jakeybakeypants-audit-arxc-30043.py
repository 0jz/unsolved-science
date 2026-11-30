#!/usr/bin/env python3
"""Deterministic spec audit and Kloosterman/Mesnager bentness verification for ARXC-30043.

Fetches live arXiv abstract and HTML structure for arXiv:2109.13421v1
("An Open Problem on the Bentness of Mesnager's Functions", Tang et al. 2021),
exposing that the abstract explicitly states "thus settling an open problem of Mesnager"
(cut off by catalog truncation!), audits Software Engineering misclassification and
missing verifier, and exhaustively verifies Tang et al.'s K_m(a^{2^m+1}) = 4 sufficiency
theorem over GF(2^4) and GF(2^8) via exact Walsh-Hadamard transforms.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2109.13421v1"
ARXIV_HTML_URL = "https://arxiv.org/html/2109.13421v1"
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
    meta = {
        "arxiv_id": "2109.13421v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "authors": authors,
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
        "settles_open_problem_in_abstract": "thus settling an open problem of Mesnager" in abs_text,
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "headings": headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30043"), None)
    if rec is None:
        raise RuntimeError("ARXC-30043 not found in formal-sciences.json")
    verifier_rel = rec.get("verification", {}).get("verifier_repo", "")
    verifier_path = REPO_ROOT / verifier_rel if verifier_rel else None
    stmt = rec.get("statement", "")
    return {
        "catalog_status": rec.get("status"),
        "catalog_field": rec.get("field"),
        "catalog_subfield": rec.get("subfield"),
        "catalog_scinet_subfield_id": rec.get("scinet_subfield_id"),
        "catalog_tier": rec.get("verification", {}).get("tier"),
        "catalog_adapter": rec.get("verification", {}).get("adapter"),
        "catalog_verifier_repo": verifier_rel,
        "verifier_repo_exists": bool(verifier_path and verifier_path.exists()),
        "catalog_statement_char_count": len(stmt),
        "catalog_statement_truncated": stmt.endswith("..."),
        "truncation_hides_settled_phrase": "settling" not in stmt,
    }


def gf2_mul(a: int, b: int, poly: int, deg: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << deg):
            a ^= poly
        b >>= 1
    return res


def build_gf_tables(deg: int, poly: int) -> tuple[list[int], list[int], list[int]]:
    """Return (exp_table, log_table, trace_table) for GF(2^deg) with primitive poly."""
    q_minus_1 = (1 << deg) - 1
    exp_tbl = [0] * (2 * q_minus_1)
    log_tbl = [-1] * (1 << deg)
    x = 1
    for i in range(q_minus_1):
        exp_tbl[i] = x
        exp_tbl[i + q_minus_1] = x
        log_tbl[x] = i
        x = gf2_mul(x, 2, poly, deg)
    if len(set(exp_tbl[:q_minus_1])) != q_minus_1:
        raise ValueError(f"Poly {hex(poly)} is not primitive for deg={deg}")

    trace_tbl = [0] * (1 << deg)
    for elem in range(1 << deg):
        t = 0
        cur = elem
        for _ in range(deg):
            t ^= cur
            cur = gf2_mul(cur, cur, poly, deg)
        assert t in (0, 1)
        trace_tbl[elem] = t
    return exp_tbl, log_tbl, trace_tbl


def fwht_int(vals: list[int]) -> list[int]:
    n_tot = len(vals)
    a = vals[:]
    h = 1
    while h < n_tot:
        for i in range(0, n_tot, 2 * h):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return a


def verify_mesnager_kloosterman(m: int, poly_n: int) -> dict:
    n = 2 * m
    size = 1 << n
    q_m = 1 << m
    exp_tbl, log_tbl, trace_n = build_gf_tables(n, poly_n)
    order_n = size - 1
    # Subfield GF(2^m)* generated by alpha^((2^n-1)/(2^m-1)) = alpha^(2^m + 1)
    step_m = q_m + 1
    # Subfield GF(4)* generated by alpha^((2^n-1)/3)
    step_4 = order_n // 3
    assert order_n % 3 == 0

    # Absolute trace Tr_1^m on subfield GF(2^m) inside GF(2^n):
    # For y in GF(2^m), Tr_1^m(y) = sum_{j=0}^{m-1} y^(2^j).
    def trace_m(elem: int) -> int:
        t = 0
        cur = elem
        for _ in range(m):
            t ^= cur
            cur = gf2_mul(cur, cur, poly_n, n)
        assert t in (0, 1)
        return t

    # Relative trace Tr_1^2(z) for z in GF(4) subset GF(2^n): z + z^2
    def trace_2(elem: int) -> int:
        sq = gf2_mul(elem, elem, poly_n, n)
        t = elem ^ sq
        assert t in (0, 1)
        return t

    # Precompute Kloosterman sum K_m(c) for every c in GF(2^m)* (elements alpha^(j * step_m))
    # K_m(c) = 1 + sum_{x in GF(2^m)*} (-1)^Tr_1^m(c*x + x^-1)
    subfield_m_elems = [exp_tbl[(j * step_m) % order_n] for j in range(q_m - 1)]
    kloosterman_by_c: dict[int, int] = {}
    for c in subfield_m_elems:
        lc = log_tbl[c]
        s = 1
        for x in subfield_m_elems:
            lx = log_tbl[x]
            cx = exp_tbl[(lc + lx) % order_n]
            inv_x = exp_tbl[(order_n - lx) % order_n]
            s += -1 if trace_m(cx ^ inv_x) else 1
        kloosterman_by_c[c] = s

    # Precompute x^(2^m - 1) and x^((2^n - 1)/3) lookup tables
    exp1 = q_m - 1
    pow1 = [0] * size
    pow2 = [0] * size
    for x in range(1, size):
        lx = log_tbl[x]
        pow1[x] = exp_tbl[(lx * exp1) % order_n]
        pow2[x] = exp_tbl[(lx * step_4) % order_n]

    b_elems = [exp_tbl[(j * step_4) % order_n] for j in range(3)]
    target_walsh = 1 << m

    total_pairs = 0
    k4_pairs = 0
    k4_bent_pairs = 0
    non_k4_bent_pairs = 0
    kloosterman_spectrum_of_bent: dict[int, int] = {}

    for a in range(1, size):
        la = log_tbl[a]
        c = exp_tbl[(la * step_m) % order_n]  # a^(2^m + 1)
        km_val = kloosterman_by_c[c]
        tr1_arr = [0] * size
        for x in range(1, size):
            tr1_arr[x] = trace_n[exp_tbl[(la + log_tbl[pow1[x]]) % order_n]]
        for b in b_elems:
            lb = log_tbl[b]
            tt = [0] * size
            for x in range(size):
                t2 = trace_2(exp_tbl[(lb + log_tbl[pow2[x]]) % order_n]) if x else 0
                tt[x] = -1 if (tr1_arr[x] ^ t2) else 1
            wh = fwht_int(tt)
            is_bent = all(abs(w) == target_walsh for w in wh)
            total_pairs += 1
            if km_val == 4:
                k4_pairs += 1
                if is_bent:
                    k4_bent_pairs += 1
            else:
                if is_bent:
                    non_k4_bent_pairs += 1
            if is_bent:
                kloosterman_spectrum_of_bent[km_val] = kloosterman_spectrum_of_bent.get(km_val, 0) + 1

    return {
        "m": m,
        "n": n,
        "total_pairs_a_b": total_pairs,
        "pairs_with_Km_eq_4": k4_pairs,
        "bent_among_Km_eq_4": k4_bent_pairs,
        "k4_sufficiency_rate_pct": round(k4_bent_pairs / k4_pairs * 100.0, 2) if k4_pairs else 0.0,
        "bent_with_Km_neq_4": non_k4_bent_pairs,
        "kloosterman_values_for_bent_pairs": {str(k): v for k, v in sorted(kloosterman_spectrum_of_bent.items())},
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    # Primitive polynomials: GF(2^4): x^4 + x + 1 (0x13); GF(2^8): x^8 + x^4 + x^3 + x^2 + 1 (0x11d)
    gf_checks = [
        verify_mesnager_kloosterman(2, 0x13),
        verify_mesnager_kloosterman(4, 0x11D),
    ]
    report = {
        "problem_id": "ARXC-30043",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "exhaustive_mesnager_kloosterman_verification": gf_checks,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
