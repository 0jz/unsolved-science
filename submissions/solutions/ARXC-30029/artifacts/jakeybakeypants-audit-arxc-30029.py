#!/usr/bin/env python3
"""Deterministic spec audit and Boolean-function Fourier/Tomaszewski analysis for ARXC-30029.

Fetches live arXiv abstract and HTML structure for arXiv:1204.6447v1
("Open Problems in Analysis of Boolean Functions", Ryan O'Donnell, Simons Symposium 2012),
extracts all 27 bold problem headers, audits local catalog and verifier existence,
and computes exact Walsh-Hadamard Fourier Entropy-Influence (FEI) ratios and
Tomaszewski signed-sum probabilities for small n to formalize ARXC-30029-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1204.6447v1"
ARXIV_HTML_URL = "https://arxiv.org/html/1204.6447v1"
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
    bolds = re.findall(r'class="ltx_text ltx_font_bold"[^>]*>(.*?)</span>', paper_html, re.S)
    problem_titles = [" ".join(re.sub(r"<[^>]+>", "", b).split()) for b in bolds]
    meta = {
        "arxiv_id": "1204.6447v1",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "problem_count": len(problem_titles),
        "problem_titles": problem_titles,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30029"), None)
    if rec is None:
        raise RuntimeError("ARXC-30029 not found in formal-sciences.json")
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


def fwht(vals: list[float]) -> list[float]:
    """Exact Fast Walsh-Hadamard Transform returning f_hat(S) over {0,1}^n."""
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
    return [v / n_tot for v in a]


def fei_metrics(n: int, fn_name: str) -> dict:
    size = 1 << n
    if fn_name == "majority":
        vals = [1.0 if x.bit_count() > n / 2 else -1.0 for x in range(size)]
    elif fn_name == "and":
        vals = [-1.0 if x == size - 1 else 1.0 for x in range(size)]
    elif fn_name == "tribes_2":
        # Pairs of variables: OR of pairs ANDed? Standard: AND of OR-blocks of size 2
        assert n % 2 == 0
        vals = []
        for x in range(size):
            ok = True
            for b in range(0, n, 2):
                if ((x >> b) & 3) == 0:
                    ok = False
                    break
            vals.append(-1.0 if ok else 1.0)
    else:
        raise ValueError(fn_name)
    fhat = fwht(vals)
    total_inf = sum(s.bit_count() * (c * c) for s, c in enumerate(fhat))
    entropy = sum(-(c * c) * math.log2(c * c) for c in fhat if c * c > 1e-18)
    return {
        "function": f"{fn_name}_n{n}",
        "total_influence": round(total_inf, 6),
        "fourier_entropy_bits": round(entropy, 6),
        "fei_ratio": round(entropy / total_inf, 6) if total_inf > 0 else 0.0,
    }


def tomaszewski_equal_weights(k: int) -> dict:
    # Exact Pr_{x in {+1,-1}^k}[ |sum x_i / sqrt(k)| <= 1 ] = Pr[ |2*m - k| <= sqrt(k) ]
    bound = math.sqrt(k)
    favorable = sum(
        math.comb(k, m)
        for m in range(k + 1)
        if abs(2 * m - k) <= bound + 1e-12
    )
    total = 1 << k
    return {
        "k": k,
        "favorable": favorable,
        "total": total,
        "probability": round(favorable / total, 6),
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    fei_rows = [
        fei_metrics(5, "majority"),
        fei_metrics(9, "majority"),
        fei_metrics(6, "and"),
        fei_metrics(8, "and"),
        fei_metrics(6, "tribes_2"),
        fei_metrics(8, "tribes_2"),
    ]
    tom_rows = [tomaszewski_equal_weights(k) for k in range(2, 9)]
    report = {
        "problem_id": "ARXC-30029",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "known_solved_problems_since_2012": [
            "Tomaszewski's Conjecture (Keller & Klein, 2020/2022)",
            "Sensitivity versus Block Sensitivity (Huang, 2019)",
            "Polynomial Freiman-Ruzsa Conjecture in F_2^n (Gowers-Green-Manners-Tao, 2023)",
            "Bernoulli Conjecture (Bednorz & Latala, 2014)",
        ],
        "small_n_fei_and_tomaszewski_checks": {
            "fei_ratios": fei_rows,
            "tomaszewski_equal_weights": tom_rows,
        },
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
