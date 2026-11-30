#!/usr/bin/env python3
"""Live specification audit + deterministic ODE non-identifiability check for LIFE-20069.

Queries Crossref, OpenAlex, and NCBI PMC JATS XML live using Python 3.12 stdlib
only, checks whether verifiers/pending/life-20069 exists in the repository, and
demonstrates deterministic parameter non-identifiability (baseline trajectory fit
vs. out-of-distribution perturbation divergence) in a physiological feedback ODE.
"""
from __future__ import annotations

import json
import math
import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.3389/fphys.2010.00003"
PMID = "21423346"
PMCID = "PMC3059972"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20069)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20069-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_bytes(url: str, timeout: int = 20) -> bytes:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def ode_sloppiness_demo() -> dict:
    """Compare two parameterizations of a 2-compartment physiological clearance/feedback
    ODE (dx/dt = u - (k_e + k_12)*x + k_21*y, dy/dt = k_12*x - k_21*y) where
    observed state x(t) is nearly identical at baseline u=1.0, yet internal pool y(t)
    and post-perturbation response (50% clearance block) diverge sharply.
    """
    dt = 0.02
    steps = 500  # t in [0, 10]

    def simulate(k_e: float, k_12: float, k_21: float, u_func) -> tuple[list[float], list[float]]:
        x, y = 0.0, 0.0
        xs, ys = [], []
        for s in range(steps):
            t = s * dt
            u = u_func(t)
            dx = u - (k_e + k_12) * x + k_21 * y
            dy = k_12 * x - k_21 * y
            x += dt * dx
            y += dt * dy
            xs.append(x)
            ys.append(y)
        return xs, ys

    # Parameter set A (fast exchange, small peripheral sink) vs B (slow exchange, 10x slower k_21)
    p_a = (1.0, 0.25, 0.25)
    p_b = (1.0, 0.05, 0.025)
    x_a_base, y_a_base = simulate(*p_a, lambda t: 1.0)
    x_b_base, y_b_base = simulate(*p_b, lambda t: 1.0)
    base_rmse = math.sqrt(sum((a - b) ** 2 for a, b in zip(x_a_base, x_b_base)) / steps)

    # Perturbation: step bolus + 50% clearance inhibition for t >= 5.0
    def pert_u(t: float) -> float:
        return 1.0 if t < 5.0 else 2.5

    x_a_pert, _ = simulate(0.5 * p_a[0], p_a[1], p_a[2], pert_u)
    x_b_pert, _ = simulate(0.5 * p_b[0], p_b[1], p_b[2], pert_u)
    pert_rmse = math.sqrt(sum((a - b) ** 2 for a, b in zip(x_a_pert[250:], x_b_pert[250:])) / 250)
    hidden_y_rel_diff = abs(y_a_base[-1] - y_b_base[-1]) / max(y_a_base[-1], 1e-9)

    return {
        "params_a": {"k_e": p_a[0], "k_12": p_a[1], "k_21": p_a[2]},
        "params_b": {"k_e": p_b[0], "k_12": p_b[1], "k_21": p_b[2]},
        "baseline_observed_x_rmse": round(base_rmse, 4),
        "perturbed_observed_x_rmse": round(pert_rmse, 4),
        "hidden_compartment_y_rel_diff": round(hidden_y_rel_diff, 4),
        "demonstrates_unidentifiable_perturbation_divergence": (
            base_rmse < 0.06 and pert_rmse > 5.0 * base_rmse and hidden_y_rel_diff > 0.50
        ),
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
    inv = oa_raw.get("abstract_inverted_index") or {}
    words = {pos: word for word, poss in inv.items() for pos in poss}
    oa_abs = " ".join(words[i] for i in sorted(words))
    pt = oa_raw.get("primary_topic") or {}
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "abstract_truncated_mid_sentence": oa_abs.endswith("without in-depth insights into the systems"),
        "primary_topic": {
            "id": pt.get("id"),
            "display_name": pt.get("display_name"),
            "score": pt.get("score"),
            "subfield": (pt.get("subfield") or {}).get("display_name"),
        },
    }

    # 3. NCBI PMC JATS XML check
    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    root = ET.fromstring(pmc_xml)
    art = root.find(".//article")
    sections = [
        "".join(s.find("title").itertext()).strip()
        for s in root.findall(".//body/sec")
        if s.find("title") is not None
    ]
    paragraphs = [" ".join("".join(p.itertext()).split()) for p in root.findall(".//body//p")]
    pmc_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "jats_article_type": art.attrib.get("article-type") if art is not None else None,
        "section_titles": sections,
        "body_paragraph_count": len(paragraphs),
        "body_word_count": sum(len(p.split()) for p in paragraphs),
        "invokes_journal_forum_for_submissions": "this journal attempts to provide a forum" in " ".join(paragraphs).lower(),
    }

    # 4. Deterministic ODE identifiability loophole demonstration
    ode_check = ode_sloppiness_demo()

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20069"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20069",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_inaugural_editorial": pmc_audit["jats_article_type"] == "editorial",
        "crossref_missing_refs_and_abstract": (
            crossref_audit["reference_count"] == 0 and not crossref_audit["has_abstract"]
        ),
        "openalex_abstract_truncated_and_low_topic_score": (
            openalex_audit["abstract_truncated_mid_sentence"]
            and float(openalex_audit["primary_topic"]["score"] or 0.0) < 0.4
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "ode_sloppiness_loophole_verified": ode_check["demonstrates_unidentifiable_perturbation_divergence"],
    }

    report = {
        "problem_id": "LIFE-20069",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi_pmc": pmc_audit,
        "deterministic_ode_identifiability_check": ode_check,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = all(loophole_checks.values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
