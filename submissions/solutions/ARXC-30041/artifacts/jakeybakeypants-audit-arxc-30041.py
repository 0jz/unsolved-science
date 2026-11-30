#!/usr/bin/env python3
"""Deterministic spec audit and dynamical-system convergence analysis for ARXC-30041.

Fetches live arXiv abstract and HTML structure for arXiv:1212.0220v1
("Metaheuristic Optimization: Algorithm Analysis and Open Problems", Xin-She Yang 2012),
checks local catalog (including overlap with ARXC-30037) and verifier existence,
and computes exact PSO spectral-radius stability/divergence regimes (Sec 2.2) and
Simulated Annealing logarithmic vs. geometric cooling freeze-out gaps (Sec 2.1)
to formalize anti-loophole benchmark ARXC-30041-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1212.0220v1"
ARXIV_HTML_URL = "https://arxiv.org/html/1212.0220v1"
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
        "arxiv_id": "1212.0220v1",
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
    rec = next((r for r in records if r.get("id") == "ARXC-30041"), None)
    if rec is None:
        raise RuntimeError("ARXC-30041 not found in formal-sciences.json")
    rec_30037 = next((r for r in records if r.get("id") == "ARXC-30037"), None)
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
        "related_same_author_catalog_entry": rec_30037["id"] + ": " + rec_30037["title"] if rec_30037 else None,
    }


def pso_spectral_radius(w: float, phi: float) -> float:
    """Exact spectral radius rho(A) of 2x2 deterministic PSO matrix [[w, -phi], [w, 1 - phi]]."""
    tr = w + 1.0 - phi
    det = w
    disc = tr * tr - 4.0 * det
    if disc >= 0.0:
        s = math.sqrt(disc)
        return max(abs(0.5 * (tr + s)), abs(0.5 * (tr - s)))
    # Complex conjugate eigenvalues have modulus sqrt(det)
    return math.sqrt(abs(det))


def compute_convergence_loophole_metrics() -> dict:
    # 1. PSO deterministic stability (rho < 1 required; Clerc-Kennedy 2002 constriction uses w=0.7298, phi=1.4962*2*0.5~1.496)
    pso_configs = [
        ("clerc_kennedy_constricted", 0.7298, 1.4962),
        ("unit_circle_oscillatory", 1.0, 2.0),
        ("divergent_unbounded", 1.1, 2.5),
        ("premature_collapse_phi0", 0.5, 0.0),
    ]
    pso_rows = []
    for label, w, phi in pso_configs:
        rho = pso_spectral_radius(w, phi)
        pso_rows.append({
            "regime": label,
            "w": w,
            "phi": phi,
            "spectral_radius_rho": round(rho, 6),
            "convergent_rho_lt_1": rho < 1.0 - 1e-12,
            "step100_amplitude_factor": round(rho ** 100, 6) if rho <= 2.0 else None,
        })

    # 2. Simulated Annealing Geman-Geman logarithmic cooling vs. 0.99^k geometric cooling
    #    Escape probability exp(-DeltaE / T_k) for barrier DeltaE = 1.0, T_0 = 1.0
    sa_rows = []
    for k in (100, 1000, 5000, 10000):
        t_log = 1.0 / math.log(1.0 + k)
        t_geom = 0.99 ** k
        p_escape_log = math.exp(-1.0 / t_log)
        p_escape_geom = math.exp(-1.0 / t_geom) if t_geom > 1e-3 else 0.0
        sa_rows.append({
            "step_k": k,
            "T_log_over_T0": round(t_log, 6),
            "T_geom_099_over_T0": t_geom,
            "escape_prob_log": round(p_escape_log, 8),
            "escape_prob_geom_099": p_escape_geom,
        })

    return {
        "pso_2x2_spectral_radius_regimes": pso_rows,
        "simulated_annealing_cooling_freezeout": sa_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_convergence_loophole_metrics()
    report = {
        "problem_id": "ARXC-30041",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "convergence_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
