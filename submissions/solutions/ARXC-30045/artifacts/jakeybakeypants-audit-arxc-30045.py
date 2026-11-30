#!/usr/bin/env python3
"""Deterministic spec audit and preemptive scheduling analysis for ARXC-30045.

Fetches live arXiv abstract and HTML structure for arXiv:1502.04600v1
("Structural Properties of an Open Problem in Preemptive Scheduling", Chen et al. 2015),
audits Software Engineering misclassification, 353-char truncation (which hides the
actual P2|pmtn,r_j,in-tree,p_j=1|sum C_j complexity question), and missing verifier,
and proves an exact 7-job in-tree gap (non-preemptive 18 vs. 1/2-dyadic preemptive 17)
plus float64 underflow of the paper's 2^{-2n+1} minimum shift bound at n >= 27
to formalize anti-loophole benchmark ARXC-30045-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.request
from fractions import Fraction
from functools import lru_cache

ARXIV_ABS_URL = "https://arxiv.org/abs/1502.04600v1"
ARXIV_HTML_URL = "https://arxiv.org/html/1502.04600v1"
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
        "arxiv_id": "1502.04600v1",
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
        "headings": headings,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30045"), None)
    if rec is None:
        raise RuntimeError("ARXC-30045 not found in formal-sciences.json")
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
        "truncation_omits_in_tree_and_complexity": "in-tree" not in stmt and "complexity" not in stmt,
    }


def solve_p2_intree(n: int, parents: list[list[int]], release_halves: list[int], step_halves: int) -> Fraction:
    init_rem = tuple([2] * n)

    @lru_cache(None)
    def dp(rem: tuple[int, ...], t: int) -> int:
        if all(r == 0 for r in rem):
            return 0
        if t > 30:
            return 10**9
        avail = [
            i for i in range(n)
            if rem[i] > 0 and release_halves[i] <= t and all(rem[p] == 0 for p in parents[i])
        ]
        if not avail:
            return dp(rem, t + step_halves)
        best = 10**9
        choices = [(avail[i],) for i in range(len(avail))]
        for i in range(len(avail)):
            for j in range(i + 1, len(avail)):
                choices.append((avail[i], avail[j]))
        for ch in choices:
            new_rem = list(rem)
            comp = 0
            for idx in ch:
                new_rem[idx] -= step_halves
                if new_rem[idx] == 0:
                    comp += t + step_halves
            best = min(best, comp + dp(tuple(new_rem), t + step_halves))
        return best

    return Fraction(dp(init_rem, 0), 2)


def compute_scheduling_loophole_metrics() -> dict:
    # 7-job unit-time in-tree with zero release dates:
    # J0,J1,J2 roots; J3<-[J0,J1]; J4<-[J2]; J5<-[J3,J4]; J6<-[J5].
    parents = [[], [], [], [0, 1], [2], [3, 4], [5]]
    release = [0] * 7
    non_preempt = solve_p2_intree(7, parents, release, 2)
    half_preempt = solve_p2_intree(7, parents, release, 1)

    # Dyadic minimum shift 2^{-2n+1} vs IEEE-754 float64 spacing (2^-52)
    shift_rows = []
    for n in (5, 10, 20, 27, 30):
        exp = -2 * n + 1
        shift_rows.append({
            "n_jobs": n,
            "min_shift_exponent": exp,
            "min_shift_exact_denom": 1 << (-exp),
            "below_float64_eps_2_m52": exp < -52,
        })

    return {
        "intree_7job_p2_sum_cj": {
            "non_preemptive_opt": str(non_preempt),
            "dyadic_half_preemptive_opt": str(half_preempt),
            "non_preemptive_suboptimality_pct": round(float((non_preempt - half_preempt) / half_preempt) * 100.0, 2),
        },
        "minimum_shift_dyadic_scaling": shift_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_scheduling_loophole_metrics()
    report = {
        "problem_id": "ARXC-30045",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "scheduling_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
