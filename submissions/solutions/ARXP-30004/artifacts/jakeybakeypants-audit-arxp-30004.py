#!/usr/bin/env python3
"""Spec audit & mathematical-biology identifiability loophole check for ARXP-30004.

Queries live arXiv metadata (2206.09516v1) and Crossref REST API
(10.1016/j.mbs.2022.108926) for Vittadello & Stumpf (2022), "Open Problems in
Mathematical Biology", audits the catalog entry in
web/data/shards/physical-sciences.json, and demonstrates exact structural
parameter non-identifiability and sloppy Fisher Information conditioning.
"""

from __future__ import annotations

import html
import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/2206.09516v1"
CROSSREF_DOI_URL = "https://api.crossref.org/works/10.1016/j.mbs.2022.108926"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"


def fetch_arxiv_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        ARXIV_ABS_URL,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        page = resp.read().decode("utf-8", errors="replace")

    titles = re.findall(r'name="citation_title"\s+content="([^"]+)"', page)
    authors = re.findall(r'name="citation_author"\s+content="([^"]+)"', page)
    dates = re.findall(r'name="citation_date"\s+content="([^"]+)"', page)
    m_abs = re.search(r'<blockquote class="abstract[^"]*">(.*?)</blockquote>', page, re.S)
    abstract = ""
    if m_abs:
        abstract = html.unescape(re.sub(r"<[^>]+>", "", m_abs.group(1)))
        abstract = " ".join(abstract.replace("Abstract:", "", 1).split())

    m_subj = re.search(r'<td class="tablecell subjects">(.*?)</td>', page, re.S)
    subjects = ""
    if m_subj:
        subjects = " ".join(html.unescape(re.sub(r"<[^>]+>", "", m_subj.group(1))).split())

    return {
        "arxiv_id": "2206.09516v1",
        "title": titles[0] if titles else "",
        "authors": authors,
        "citation_date": dates[0] if dates else "",
        "subjects": subjects,
        "full_abstract_chars": len(abstract),
        "full_abstract": abstract,
    }


def fetch_crossref_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        CROSSREF_DOI_URL,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": msg.get("DOI"),
        "container_title": (msg.get("container-title") or [None])[0],
        "published_date_parts": (msg.get("published") or {}).get("date-parts"),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def audit_catalog_entry(full_abstract_chars: int) -> dict[str, object]:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    prob = next(p for p in shard if p["id"] == "ARXP-30004")
    stmt = prob["statement"]
    verif = prob["verification"]
    verifier_dir = REPO_ROOT / verif["verifier_repo"]
    numeric_tokens = re.findall(r"(?<![A-Za-z0-9])\d+(?:\.\d+)?(?![A-Za-z0-9])", stmt)
    return {
        "problem_id": prob["id"],
        "catalog_subfield": prob["subfield"],
        "catalog_scinet_subfield_id": prob["scinet_subfield_id"],
        "statement_chars": len(stmt),
        "truncated_ellipsis": stmt.endswith("..."),
        "retained_abstract_pct": round(100.0 * len(stmt) / full_abstract_chars, 2),
        "numeric_tokens_in_statement": numeric_tokens,
        "tier": verif["tier"],
        "adapter": verif["adapter"],
        "verifier_repo": verif["verifier_repo"],
        "verifier_repo_exists": verifier_dir.exists(),
    }


def cascade_observable(t: float, k1: float, k2: float, scale: float) -> float:
    """Linear two-compartment cascade x1' = -k1*x1, x2' = k1*x1 - k2*x2, y = scale*x2."""
    return scale * (k1 / (k2 - k1)) * (math.exp(-k1 * t) - math.exp(-k2 * t))


def fim_2x2_condition_number(lam1: float, lam2: float) -> dict[str, float]:
    """Exact 2x2 FIM J^T J for decay rate parameters (lam1, lam2) in y(t) = e^(-lam1*t) + e^(-lam2*t)."""
    ts = [0.25 * i for i in range(1, 41)]  # t = 0.25 .. 10.0
    f11 = f12 = f22 = 0.0
    for t in ts:
        j1 = -t * math.exp(-lam1 * t)
        j2 = -t * math.exp(-lam2 * t)
        f11 += j1 * j1
        f12 += j1 * j2
        f22 += j2 * j2
    tr = f11 + f22
    det = f11 * f22 - f12 * f12
    disc = math.sqrt(max(0.0, (f11 - f22) ** 2 + 4.0 * f12 * f12))
    eig_max = 0.5 * (tr + disc)
    eig_min = 0.5 * (tr - disc)
    return {
        "eig_max": float(f"{eig_max:.6e}"),
        "eig_min": float(f"{eig_min:.6e}"),
        "condition_number": float(f"{(eig_max / eig_min):.6e}"),
        "det": float(f"{det:.6e}"),
    }


def identifiability_loophole_checks() -> dict[str, object]:
    # Exact structural non-identifiability under (k1, k2, scale) -> (k2, k1, scale * k2 / k1):
    ts = [0.1 * i for i in range(1, 101)]
    k1, k2, scale = 0.4, 1.7, 2.5
    max_obs_diff = max(
        abs(
            cascade_observable(t, k1, k2, scale)
            - cascade_observable(t, k2, k1, scale * (k1 / k2))
        )
        for t in ts
    )
    return {
        "structural_nonidentifiability_params_A": [k1, k2, scale],
        "structural_nonidentifiability_params_B": [k2, k1, round(scale * k1 / k2, 6)],
        "max_observable_trajectory_diff": max_obs_diff,
        "fim_well_separated_rates_1_vs_5": fim_2x2_condition_number(1.0, 5.0),
        "fim_sloppy_close_rates_1_vs_1.05": fim_2x2_condition_number(1.0, 1.05),
    }


def main() -> None:
    arxiv_meta = fetch_arxiv_metadata()
    report = {
        "arxiv": arxiv_meta,
        "crossref": fetch_crossref_metadata(),
        "catalog": audit_catalog_entry(int(arxiv_meta["full_abstract_chars"])),
        "physics_checks": identifiability_loophole_checks(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
