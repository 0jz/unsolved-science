#!/usr/bin/env python3
"""Deterministic spec audit and mobile-robot geometric loophole analysis for ARXC-30023.

Fetches live arXiv abstract and HTML structure for arXiv:1111.2259v1
("A Survey on Open Problems for Mobile Robots", Bandettini et al. 2011),
checks local catalog and verifier existence, and computes exact opaque-disk
visibility occlusion cones (Sec 2, n <= 4 vs. n > 4 fat robots) and boundary
patrolling idleness gaps (Sec 3) to formalize ARXC-30023-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1111.2259v1"
ARXIV_HTML_URL = "https://arxiv.org/html/1111.2259v1"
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
        "arxiv_id": "1111.2259v1",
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
    rec = next((r for r in records if r.get("id") == "ARXC-30023"), None)
    if rec is None:
        raise RuntimeError("ARXC-30023 not found in formal-sciences.json")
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


def compute_mobile_robot_loophole_metrics() -> dict:
    # 1. Opaque unit-disk ("fat") robot angular occlusion (radius r=1, center distance d >= 2):
    #    Each disk blocks 2 * arcsin(1 / d) radians. At d = 2 (tangent), one disk blocks 60 deg (16.6667%).
    single_cone_deg_at_d2 = math.degrees(2.0 * math.asin(1.0 / 2.0))
    occlusion_rows = []
    for n_robots in (2, 3, 4, 5, 6):
        n_others = n_robots - 1
        max_disjoint_occluded_deg = min(360.0, n_others * single_cone_deg_at_d2)
        occlusion_rows.append({
            "n_robots": n_robots,
            "known_solvable_in_survey": n_robots <= 4,
            "max_tangent_occluded_fov_deg": round(max_disjoint_occluded_deg, 2),
            "max_tangent_occluded_fov_pct": round((max_disjoint_occluded_deg / 360.0) * 100.0, 2),
        })

    # 2. Boundary Patrolling idleness on perimeter L = 100.0, v_max = 1.0, touch visibility (r_vis = 0):
    #    Cyclic unidirectional sweep idleness = L / k; naive segment bounce idleness at endpoints = 2 * L / k.
    L = 100.0
    v_max = 1.0
    patrol_rows = []
    for k in (1, 2, 4, 8):
        cyclic_idle = L / (k * v_max)
        bounce_idle = 2.0 * L / (k * v_max)
        patrol_rows.append({
            "k_robots": k,
            "cyclic_sweep_max_idleness": round(cyclic_idle, 4),
            "segment_bounce_max_idleness": round(bounce_idle, 4),
            "bounce_over_cyclic_ratio": round(bounce_idle / cyclic_idle, 2),
        })

    return {
        "fat_robot_opaque_disk_occlusion": occlusion_rows,
        "boundary_patrolling_L100_v1_idleness": patrol_rows,
    }


def main() -> int:
    arxiv_meta, html_info = fetch_arxiv_abs_and_html()
    catalog = check_catalog_and_verifier()
    metrics = compute_mobile_robot_loophole_metrics()
    report = {
        "problem_id": "ARXC-30023",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "mobile_robot_loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
