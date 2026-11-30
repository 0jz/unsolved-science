#!/usr/bin/env python3
"""Live specification audit + deterministic 1/f non-critical loophole test for LIFE-20067.

Queries Crossref, OpenAlex, and NCBI PMC JATS XML live using Python 3.12 stdlib
only, verifies whether verifiers/pending/life-20067 exists, and runs a fixed-seed
non-critical AR(1)-mixture spectral simulation demonstrating why naive log-log
power-law fits fail to distinguish self-organized criticality (SOC) from trivial
multi-timescale relaxation.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.3389/fnhum.2014.00796"
PMID = "25339891"
PMCID = "PMC4187580"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20067)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20067-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_bytes(url: str, timeout: int = 20) -> bytes:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def noncritical_1f_loophole_sim(seed: int = 20067) -> dict:
    """Simulate a strictly non-critical sum of 3 independent AR(1) processes and
    measure its Welch-averaged log-log OLS 1/f^alpha spectral fit R^2.
    """
    rng = random.Random(seed)
    seg_len = 256
    n_segs = 16
    phis = (0.35, 0.85, 0.985)
    states = [0.0, 0.0, 0.0]
    for _ in range(200):
        states = [p * s + rng.gauss(0.0, 1.0) for p, s in zip(phis, states)]

    avg_power = [0.0] * 64
    two_pi_over_n = 2.0 * math.pi / seg_len
    for _ in range(n_segs):
        seg = []
        for _ in range(seg_len):
            states = [p * s + rng.gauss(0.0, 1.0) for p, s in zip(phis, states)]
            seg.append(sum(states))
        mean = sum(seg) / seg_len
        centered = [x - mean for x in seg]
        for idx, k in enumerate(range(1, 65)):
            re_p = sum(centered[t] * math.cos(two_pi_over_n * k * t) for t in range(seg_len))
            im_p = sum(centered[t] * math.sin(two_pi_over_n * k * t) for t in range(seg_len))
            avg_power[idx] += (re_p * re_p + im_p * im_p) / seg_len

    xs = [math.log10(k) for k in range(1, 65)]
    ys = [math.log10(max(p / n_segs, 1e-12)) for p in avg_power]

    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    syy = sum((y - my) ** 2 for y in ys)
    slope = sxy / sxx
    r2 = (sxy * sxy) / (sxx * syy)
    return {
        "seed": seed,
        "segments": n_segs,
        "segment_length": seg_len,
        "ar1_phis": list(phis),
        "is_critical_process": False,
        "naive_loglog_alpha": round(-slope, 4),
        "naive_loglog_r2": round(r2, 4),
        "spurious_1f_r2_gt_0_85": r2 > 0.85,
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
        "first_author": " ".join(
            filter(
                None,
                [
                    (cr_msg.get("author") or [{}])[0].get("given"),
                    (cr_msg.get("author") or [{}])[0].get("family"),
                ],
            )
        ),
    }

    # 2. OpenAlex check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
    }

    # 3. NCBI PMC JATS XML check
    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    root = ET.fromstring(pmc_xml)
    sections = [
        "".join(s.find("title").itertext()).strip()
        for s in root.findall(".//body/sec")
        if s.find("title") is not None
    ]
    keywords = [k.text for k in root.findall(".//kwd") if k.text]
    paragraphs = [" ".join("".join(p.itertext()).split()) for p in root.findall(".//body//p")]
    pmc_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "keywords": keywords,
        "section_titles": sections,
        "has_methods_or_results_section": any(
            k in " ".join(sections).lower() for k in ("method", "result", "data", "experiment")
        ),
        "body_paragraph_count": len(paragraphs),
        "body_word_count": sum(len(p.split()) for p in paragraphs),
    }

    # 4. Deterministic non-critical 1/f loophole simulation
    sim_check = noncritical_1f_loophole_sim()

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20067"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20067",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_theoretical_essay_no_methods_results": (
            not pmc_audit["has_methods_or_results_section"]
            and "theoretical modeling" in [k.lower() for k in pmc_audit["keywords"]]
        ),
        "no_implemented_docker_verifier": not repo_checks["verifier_exists_in_repo"],
        "naive_1f_fit_exploitable_by_noncritical_ar1_mixture": sim_check["spurious_1f_r2_gt_0_85"],
    }

    report = {
        "problem_id": "LIFE-20067",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi_pmc": pmc_audit,
        "deterministic_1f_loophole_sim": sim_check,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = all(loophole_checks.values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
