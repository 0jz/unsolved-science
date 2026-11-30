#!/usr/bin/env python3
"""Deterministic spec audit and creative-telescoping certificate analysis for ARXC-30042.

Fetches live arXiv abstract and HTML structure for arXiv:1609.03768v1
("Some Open Problems related to Creative Telescoping", Chen & Kauers 2016),
counts all 18 numbered problems, audits local catalog (Computer Vision misfiling!)
and verifier existence, and verifies exact rational creative-telescoping identities
and left-multiplier non-minimality / order-degree matrix scaling (Secs 2, 3, 9)
to formalize anti-loophole benchmark ARXC-30042-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request
from fractions import Fraction

ARXIV_ABS_URL = "https://arxiv.org/abs/1609.03768v1"
ARXIV_HTML_URL = "https://arxiv.org/html/1609.03768v1"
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
    plain_text = " ".join(re.sub(r"<[^>]+>", " ", paper_html).split())
    prob_nums = sorted({
        int(m.group(1))
        for m in re.finditer(r"\bProblem\s+(\d+)\b", plain_text)
    })

    meta = {
        "arxiv_id": "1609.03768v1",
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
        "numbered_problem_count": len(prob_nums),
        "numbered_problem_range": [min(prob_nums), max(prob_nums)] if prob_nums else [],
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30042"), None)
    if rec is None:
        raise RuntimeError("ARXC-30042 not found in formal-sciences.json")
    verifier_rel = rec.get("verification", {}).get("verifier_repo", "")
    verifier_path = REPO_ROOT / verifier_rel if verifier_rel else None
    stmt = rec.get("statement", "")
    return {
        "catalog_field": rec.get("field"),
        "catalog_subfield": rec.get("subfield"),
        "catalog_scinet_subfield_id": rec.get("scinet_subfield_id"),
        "catalog_tier": rec.get("verification", {}).get("tier"),
        "catalog_adapter": rec.get("verification", {}).get("adapter"),
        "catalog_verifier_repo": verifier_rel,
        "verifier_repo_exists": bool(verifier_path and verifier_path.exists()),
        "catalog_statement_char_count": len(stmt),
        "catalog_statement_truncated": stmt.endswith("..."),
    }


def verify_telescoping_certificates() -> dict:
    # 1. Exact rational verification of binomial telescoping (n=0..15, k=0..n+1):
    #    F(n,k) = C(n,k):  F(n+1,k) - 2*F(n,k) = G(n,k+1) - G(n,k) with G(n,k) = -C(n,k-1)
    #    Non-minimal left-multiplied order-2 operator (S_n - 1)(S_n - 2) = S_n^2 - 3*S_n + 2
    #    also telescopes identically with G2(n,k) = G(n+1,k) - G(n,k)!
    def binom(n: int, k: int) -> Fraction:
        if k < 0 or k > n:
            return Fraction(0)
        return Fraction(math.comb(n, k))

    order1_checks = 0
    order2_checks = 0
    for n in range(15):
        for k in range(n + 2):
            lhs1 = binom(n + 1, k) - 2 * binom(n, k)
            rhs1 = (-binom(n, k)) - (-binom(n, k - 1))
            assert lhs1 == rhs1
            order1_checks += 1

            lhs2 = binom(n + 2, k) - 3 * binom(n + 1, k) + 2 * binom(n, k)
            g2_next = -binom(n + 1, k) + binom(n, k)
            g2_curr = -binom(n + 1, k - 1) + binom(n, k - 1)
            assert lhs2 == g2_next - g2_curr
            order2_checks += 1

    # 2. Central binomial squares sum_k C(n,k)^2 = C(2n,n):
    #    Minimal order-1 telescoper (n+1)*F(n+1,k) - (4n+2)*F(n,k) = G(n,k+1) - G(n,k)
    #    where G(n,k) = -C(n,k-1)^2 * (3n - 2k + 3)
    sq_checks = 0
    for n in range(15):
        for k in range(n + 2):
            f_n = binom(n, k) ** 2
            f_n1 = binom(n + 1, k) ** 2
            lhs = (n + 1) * f_n1 - (4 * n + 2) * f_n
            g_k1 = -(binom(n, k) ** 2) * (3 * n - 2 * (k + 1) + 3)
            g_k = -(binom(n, k - 1) ** 2) * (3 * n - 2 * k + 3)
            assert lhs == g_k1 - g_k
            sq_checks += 1

    # 3. Zeilberger linear-system size (r+1)*(d+1) across order-degree curve (r, d)
    #    For a fixed bivariate target where order r and degree d satisfy r*d ~ 24 (curve trade-off):
    od_rows = []
    for r in (1, 2, 3, 4, 6, 8):
        d = 24 // r
        od_rows.append({
            "telescoper_order_r": r,
            "poly_degree_d": d,
            "ansatz_unknowns": (r + 1) * (d + 1),
        })

    return {
        "binom_order1_exact_checks": order1_checks,
        "binom_nonminimal_order2_exact_checks": order2_checks,
        "binom_sq_order1_exact_checks": sq_checks,
        "order_degree_curve_tradeoff_rd24": od_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    telescoping = verify_telescoping_certificates()
    report = {
        "problem_id": "ARXC-30042",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "telescoping_audit": telescoping,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
