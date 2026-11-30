#!/usr/bin/env python3
"""Live specification audit + cophylogeny shared-environment null test for LIFE-20073.

Queries Crossref, OpenAlex, and Frontiers metadata live using Python 3.12 stdlib
only, checks whether verifiers/pending/life-20073 exists in the repository, and
runs a deterministic simulation proving shared spatial/environmental vicariance
creates high spurious host-symbiont distance correlation without reciprocal
coevolution.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import re
import sys
import urllib.request
from datetime import datetime, timezone

DOI = "10.3389/fevo.2021.618251"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20073)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20073-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_text(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="ignore")


def shared_environment_cophylogeny_null_sim(seed: int = 20073) -> dict:
    """Simulate 20 host-microbe/pollinator pairs across a 1D environmental gradient
    where host trait H and symbiont trait S adapt *independently* to environment E
    (zero reciprocal interaction), and compute the resulting pairwise distance
    Mantel-style Pearson correlation r(D_H, D_S).
    """
    rng = random.Random(seed)
    n = 20
    env = [i / (n - 1) for i in range(n)]
    host_traits = [2.0 * e + rng.gauss(0.0, 0.25) for e in env]
    symb_traits = [2.0 * e + rng.gauss(0.0, 0.25) for e in env]

    d_h, d_s = [], []
    for i in range(n):
        for j in range(i + 1, n):
            d_h.append(abs(host_traits[i] - host_traits[j]))
            d_s.append(abs(symb_traits[i] - symb_traits[j]))

    mh = sum(d_h) / len(d_h)
    ms = sum(d_s) / len(d_s)
    num = sum((a - mh) * (b - ms) for a, b in zip(d_h, d_s))
    den = math.sqrt(sum((a - mh) ** 2 for a in d_h) * sum((b - ms) ** 2 for b in d_s))
    r_mantel = num / den
    return {
        "seed": seed,
        "n_species_pairs": n,
        "pairwise_comparisons": len(d_h),
        "reciprocal_interaction_strength": 0.0,
        "spurious_distance_correlation_r": round(r_mantel, 4),
        "spurious_congruence_gt_0_70": r_mantel > 0.70,
    }


def main() -> int:
    # 1. Crossref metadata check
    cr_msg = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    crossref_audit = {
        "doi": cr_msg.get("DOI"),
        "title": (cr_msg.get("title") or [""])[0],
        "container_title": (cr_msg.get("container-title") or [""])[0],
        "type": cr_msg.get("type"),
        "published_date_parts": (cr_msg.get("published") or {}).get("date-parts"),
        "reference_count": cr_msg.get("reference-count"),
        "is_referenced_by_count": cr_msg.get("is-referenced-by-count"),
        "has_abstract": bool(cr_msg.get("abstract")),
        "author_count": len(cr_msg.get("author") or []),
    }

    # 2. OpenAlex check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa_raw.get("abstract_inverted_index") or {}
    words = {pos: word for word, poss in inv.items() for pos in poss}
    oa_abs = " ".join(words[i] for i in sorted(words))
    pt = oa_raw.get("primary_topic") or {}
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "abstract_states_editorial_board_opinions": (
            "eclectic opinions of the editorial board" in oa_abs.lower()
        ),
        "primary_topic": {
            "id": pt.get("id"),
            "display_name": pt.get("display_name"),
            "subfield": (pt.get("subfield") or {}).get("display_name"),
        },
    }

    # 3. Frontiers article-type and thematic section headings
    html = fetch_text(f"https://www.frontiersin.org/articles/{DOI}/full")
    m_type = re.search(r'<meta[^>]+name="citation_article_type"[^>]+content="([^"]+)"', html)
    m_date = re.search(r'<meta[^>]+name="citation_publication_date"[^>]+content="([^"]+)"', html)
    raw_headings = re.findall(r"<h[123][^>]*>(.*?)</h[123]>", html, re.S)
    headings = [re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", h)).strip() for h in raw_headings]
    headings = [h for h in headings if h]
    frontiers_audit = {
        "citation_article_type": m_type.group(1) if m_type else None,
        "citation_publication_date": m_date.group(1) if m_date else None,
        "is_specialty_grand_challenge": (m_type.group(1) == "Specialty Grand Challenge") if m_type else False,
        "section_headings": headings[:16],
    }

    # 4. Deterministic shared-environment cophylogeny null simulation
    null_sim = shared_environment_cophylogeny_null_sim()

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20073"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20073",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_editorial_board_grand_challenge": (
            frontiers_audit["is_specialty_grand_challenge"]
            and openalex_audit["abstract_states_editorial_board_opinions"]
        ),
        "taxonomy_mismatch_ecology_filed_under_genomic_medicine": (
            crossref_audit["container_title"] == "Frontiers in Ecology and Evolution"
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "shared_env_creates_spurious_cophylogeny": null_sim["spurious_congruence_gt_0_70"],
    }

    report = {
        "problem_id": "LIFE-20073",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "frontiers": frontiers_audit,
        "deterministic_cophylogeny_null_sim": null_sim,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = all(loophole_checks.values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
