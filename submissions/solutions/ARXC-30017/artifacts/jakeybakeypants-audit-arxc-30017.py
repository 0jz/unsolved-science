#!/usr/bin/env python3
"""Deterministic spec audit and federated-learning loophole analysis for ARXC-30017.

Fetches live arXiv abstract and HTML structure for arXiv:1912.04977v3
("Advances and Open Problems in Federated Learning", Kairouz, McMahan et al.),
checks local catalog and verifier existence, and computes exact non-IID FedAvg
client-drift fixed points (Sec 3.2) and single-Byzantine linear aggregation
breakdown (Sec 5) to formalize anti-loophole benchmark ARXC-30017-B1.
"""
from __future__ import annotations

import json
import pathlib
import re
import statistics
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1912.04977v3"
ARXIV_HTML_URL = "https://arxiv.org/html/1912.04977v3"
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
    top_sections = [h for h in headings if re.match(r"^[1-9]\s", h)]

    meta = {
        "arxiv_id": "1912.04977v3",
        "title": titles[0] if titles else "",
        "citation_date": dates[0] if dates else "",
        "author_count": len(authors),
        "subjects": subjects_text,
        "abstract_char_count": len(abs_text),
    }
    html_info = {
        "html_bytes": len(paper_html),
        "section_heading_count": len(headings),
        "top_level_sections": top_sections,
    }
    return meta, html_info


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30017"), None)
    if rec is None:
        raise RuntimeError("ARXC-30017 not found in formal-sciences.json")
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


def compute_fl_loophole_metrics() -> dict:
    # 1. Exact Non-IID Client-Drift Fixed Point of FedAvg (Sec 3.1-3.2):
    #    f1(w) = 0.5 * L1 * (w - 1)^2, f2(w) = 0.5 * L2 * (w + 1)^2, L1 = 1, L2 = 9.
    #    Global F(w) = 0.5 * (f1(w) + f2(w)). Exact minimizer w* = (L1 - L2) / (L1 + L2) = -0.8.
    L1, L2 = 1.0, 9.0
    w1_star, w2_star = 1.0, -1.0
    eta = 0.05

    def global_loss(w: float) -> float:
        return 0.25 * L1 * (w - w1_star) ** 2 + 0.25 * L2 * (w - w2_star) ** 2

    w_opt = (L1 * w1_star + L2 * w2_star) / (L1 + L2)
    f_opt = global_loss(w_opt)

    drift_rows = []
    for K in (1, 5, 10, 20, 50, 100):
        a1 = (1.0 - eta * L1) ** K
        a2 = (1.0 - eta * L2) ** K
        # Fixed point w = 0.5 * ((a1*(w - w1*) + w1*) + (a2*(w - w2*) + w2*))
        # => w * (1 - 0.5*(a1 + a2)) = 0.5 * ((1 - a1)*w1* + (1 - a2)*w2*)
        w_fp = 0.5 * ((1.0 - a1) * w1_star + (1.0 - a2) * w2_star) / (1.0 - 0.5 * (a1 + a2))
        f_fp = global_loss(w_fp)
        excess = f_fp - f_opt
        drift_rows.append({
            "local_steps_K": K,
            "fedavg_fixed_point_w": round(w_fp, 6),
            "true_global_opt_w": w_opt,
            "global_loss": round(f_fp, 6),
            "excess_loss_over_opt": round(excess, 6),
            "relative_loss_inflation_pct": round((excess / f_opt) * 100.0, 2),
        })

    # 2. Single-Byzantine Breakdown of Linear FedAvg vs. Coordinate Median (Sec 5):
    #    M = 10 clients: 9 benign updates spaced evenly in [-0.04, 0.04] around 0.0,
    #    1 malicious client sends g_adv = 1000.0 * M - sum(benign).
    benign = [(-0.04 + 0.01 * i) for i in range(9)]  # sum == 0.0, mean == 0.0
    target_poison = 1000.0
    malicious = 10.0 * target_poison - sum(benign)
    all_updates = benign + [malicious]
    fedavg_agg = sum(all_updates) / len(all_updates)
    median_agg = statistics.median(all_updates)

    return {
        "non_iid_fedavg_client_drift": {
            "true_global_opt_w": w_opt,
            "true_global_opt_loss": round(f_opt, 6),
            "by_local_steps_K": drift_rows,
        },
        "byzantine_single_client_breakdown_m10": {
            "benign_mean": round(sum(benign) / len(benign), 6),
            "malicious_update": malicious,
            "fedavg_linear_mean_result": round(fedavg_agg, 6),
            "coordinate_median_result": round(median_agg, 6),
        },
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_fl_loophole_metrics()
    report = {
        "problem_id": "ARXC-30017",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "fl_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
