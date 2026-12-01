#!/usr/bin/env python3
"""Strict, auditable criteria for wet-lab candidate eligibility.

Catalog empirical problems (`is_empirical_problem`: tier3_hybrid_lab or
protocol_peer_review) span ~1,646 entries across many disciplines. Most are
not ready for a bench partner or informable by a single-cell perturbation-
transcriptome model.

This module encodes the 7 explicit criteria required for a catalog problem to
appear in `seed/wetlab_candidates.json` (which `scripts/build_community.py`
consumes at deploy time to build `web/data/wetlab_export.json`).

Being listed as a wet-lab candidate NEVER changes a problem's formal `status`
and NEVER implies experimental confirmation or clinical readiness.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.submission_lib import catalog, is_empirical_problem

SEED_PATH = ROOT / "seed" / "wetlab_candidates.json"

COST_CLASSES: tuple[str, ...] = (
    "benchtop_cell_line",
    "primary_cells",
    "co_culture",
    "organoid_or_animal",
    "clinical_cohort",
)

COST_CLASS_DESCRIPTIONS: dict[str, str] = {
    "benchtop_cell_line": "Immortalized human cell line perturbation with standard readout (e.g. RNA-seq, flow cytometry, viability).",
    "primary_cells": "Primary human cells or iPSC-derived differentiation time-course requiring tighter donor/culture control.",
    "co_culture": "Multi-cell-type human co-culture assay (e.g. effector T-cell / tumor killing or immune-stromal interaction).",
    "organoid_or_animal": "3D human organoid morphogenesis or in-vivo organismal model required to measure the target phenotype.",
    "clinical_cohort": "Human patient biospecimens or prospective clinical cohort required (highest cost and governance bar).",
}

REQUIRED_ROW_FIELDS: tuple[str, ...] = (
    "problem_id",
    "target",
    "assay_type",
    "cost_class",
    "reason",
    "source",
)

# Domains / prefixes that cannot inform a human cellular transcriptional perturbation assay.
DISALLOWED_DOMAINS = frozenset({
    "Social Sciences",
    "Humanities",
    "Economics",
    "History",
    "Philosophy",
    "Law",
    "Mathematics",
    "Computer Science",
    "Physics",
    "Astronomy",
    "Earth Sciences",
    "Geosciences",
})

DISALLOWED_ID_PREFIXES = frozenset({
    "SOC",
    "HUM",
    "ECON",
    "PHIL",
    "MATH",
    "CS",
    "PHYS",
    "ASTRO",
    "GEO",
    "MAT",
})

# Statement/title disqualifiers for perturbation-transcriptome wet-lab candidacy.
DISQUALIFYING_TOPIC_RE = re.compile(
    r"\b("
    r"density functional|dft\b|exchange-correlation|kohn-sham|"
    r"protein[- ]folding|tertiary structure|rmsd|k_cat\s*/\s*k_m|"
    r"k_on\s*/\s*k_off|residence times|metallo-beta-lactamase|"
    r"clinical[- ]trial design|epidemic nowcasting|weighted interval score|"
    r"sociolog|macroeconom|paleontolog|fossil organism|taxonomic position|"
    r"hard problem of consciousness|philosophical zombies|free will"
    r")\b",
    re.I,
)

# Bare / template / unactionable catalog statement patterns.
BARE_STATEMENT_RE = re.compile(
    r"(^peer-reviewed open frontier\s*\(|^\s*open questions?\s+in\s+[a-z0-9\s/-]{2,60}\.?\s*$)",
    re.I,
)

# Positive signal that the problem & candidate concern cellular/molecular perturbation response.
CELLULAR_PERTURBATION_RE = re.compile(
    r"\b("
    r"gene expression|transcriptom|rna-seq|scrna|perturbation|crispr|knockout|knockdown|"
    r"surface antigen|surface protein|cytokine|signaling pathway|pathway|cell[- ]line|"
    r"human cell|primary cell|organoid|small[- ]molecule|drug|mechanism of action|"
    r"senescence|gene\b|receptor|car[- ]?t|co-culture|flow cytometry|differentiation"
    r")\b",
    re.I,
)

# Recognized experimental assay readout terms (no invented clinical claims).
PLAUSIBLE_ASSAY_RE = re.compile(
    r"\b("
    r"rna-seq|scrna-seq|single-cell rna-seq|bulk rna-seq|flow cytometry|facs|"
    r"viability|co-culture|killing assay|immunofluorescence|qpcr|rt-qpcr|"
    r"elisa|western blot|mass spectrometry|proteomics|reporter assay|"
    r"organoid|microscopy|crispr screen|perturb-seq"
    r")\b",
    re.I,
)

# Criterion 7: forbidden overclaim / hype wording.
FORBIDDEN_HYPE_RE = re.compile(
    r"\b("
    r"experimentally confirmed|lab[- ]confirmed|lab[- ]verified|proven in (?:the )?lab|"
    r"cellgemma[- ]ready|clinically validated|clinical use|ready for patients|"
    r"formally solved|solved in silico"
    r")\b",
    re.I,
)

_STOPWORDS = frozenset({
    "the", "and", "for", "with", "that", "this", "from", "into", "about", "what",
    "how", "why", "are", "does", "can", "cell", "cells", "human", "response",
    "pathway", "gene", "genes", "drug", "drugs", "small", "molecule", "perturbation",
    "transcriptional", "expression", "protein", "state", "control", "program",
    "timing", "mechanism", "action",
})


def _norm_ws(text: str) -> str:
    return re.sub(r"\s+", " ", (text or "").strip())


def _extract_verbatim_quote(source: str) -> str:
    """Extract a quoted excerpt from `source` if present, else return trimmed `source`."""
    m = re.search(r'"([^"]{12,})"', source)
    if m:
        return _norm_ws(m.group(1))
    return _norm_ws(source)


def _target_tokens(target: str) -> list[str]:
    tokens = re.findall(r"[A-Za-z0-9][A-Za-z0-9_-]{2,}", target)
    return [t.lower() for t in tokens if t.lower() not in _STOPWORDS]


def evaluate_wetlab_candidate(
    problem: dict[str, Any] | None,
    row: dict[str, Any],
) -> list[str]:
    """Validate one candidate row against all 7 wet-lab readiness criteria.

    Returns a list of human-readable error strings (empty list == passes).
    """
    errs: list[str] = []
    if not isinstance(row, dict):
        return ["candidate row must be a JSON object"]

    pid = str(row.get("problem_id") or "").strip()
    if not pid:
        errs.append("missing required field 'problem_id'")

    for key in REQUIRED_ROW_FIELDS:
        val = row.get(key)
        if not isinstance(val, str) or not val.strip():
            errs.append(f"{pid or '?'}: missing or empty required string field '{key}'")

    if problem is None or not isinstance(problem, dict):
        errs.append(f"{pid or '?'}: problem not found in catalog")
        return errs

    # Criterion 1: Must be an empirical catalog problem.
    if not is_empirical_problem(problem):
        errs.append(
            f"{pid}: fails criterion 1 (not an empirical problem; requires tier3_hybrid_lab or protocol_peer_review)"
        )

    # Check domain / prefix / bare statement / disqualifying topic (Criterion 2).
    prefix = pid.partition("-")[0].upper()
    domain = str(problem.get("domain") or "").strip()
    title = _norm_ws(str(problem.get("title") or ""))
    statement = _norm_ws(str(problem.get("statement") or ""))
    stmt_status = str(problem.get("statement_status") or "").strip().lower()

    if prefix in DISALLOWED_ID_PREFIXES or domain in DISALLOWED_DOMAINS:
        errs.append(
            f"{pid}: fails criterion 2 (domain/prefix '{domain or prefix}' is outside human cellular perturbation biology)"
        )

    if stmt_status == "missing" or not statement or len(statement) < 35 or BARE_STATEMENT_RE.search(statement):
        errs.append(
            f"{pid}: fails criterion 2 (catalog statement is missing, boilerplate, or too bare to ground a wet-lab candidate)"
        )

    combined_prob_text = f"{title} {statement}"
    if DISQUALIFYING_TOPIC_RE.search(combined_prob_text):
        errs.append(
            f"{pid}: fails criterion 2 (problem topic is structural/DFT/epidemiology/non-cellular rather than cellular perturbation response)"
        )

    target = _norm_ws(str(row.get("target") or ""))
    assay_type = _norm_ws(str(row.get("assay_type") or ""))
    cost_class = str(row.get("cost_class") or "").strip()
    reason = _norm_ws(str(row.get("reason") or ""))
    source = _norm_ws(str(row.get("source") or ""))
    cost_justification = _norm_ws(str(row.get("cost_justification") or ""))

    if not CELLULAR_PERTURBATION_RE.search(f"{combined_prob_text} {target} {reason}"):
        errs.append(
            f"{pid}: fails criterion 2 (no clear cellular/molecular transcriptional perturbation response context)"
        )

    # Criterion 3: Concrete target grounded in the problem statement/title (not invented).
    if target:
        t_tokens = _target_tokens(target)
        prob_lower = combined_prob_text.lower()
        if not t_tokens or not any(tok in prob_lower for tok in t_tokens):
            errs.append(
                f"{pid}: fails criterion 3 (target '{target}' is not grounded in the catalog title/statement)"
            )

    # Criterion 4: Plausible experimental assay type named.
    if assay_type and not PLAUSIBLE_ASSAY_RE.search(assay_type):
        errs.append(
            f"{pid}: fails criterion 4 (assay_type '{assay_type}' does not name a recognized wet-lab readout)"
        )

    # Criterion 5: Fixed cost_class enum (+ optional/recommended one-line cost_justification).
    if cost_class not in COST_CLASSES:
        errs.append(
            f"{pid}: fails criterion 5 (cost_class '{cost_class}' not in {list(COST_CLASSES)})"
        )
    if "cost_justification" in row and not cost_justification:
        errs.append(f"{pid}: fails criterion 5 (cost_justification must be non-empty when present)")

    # Criterion 6: Reason + verbatim source quote from catalog statement.
    if reason and len(reason) < 25:
        errs.append(f"{pid}: fails criterion 6 (reason is too short to explain qualification)")
    if source and statement:
        quote = _extract_verbatim_quote(source)
        if len(quote) < 12 or quote.lower() not in statement.lower():
            errs.append(
                f"{pid}: fails criterion 6 (source must contain a verbatim quote >=12 chars from the catalog statement)"
            )

    # Criterion 7: No experimental confirmation or "CellGemma-ready" overclaims.
    all_candidate_text = " ".join([target, assay_type, reason, source, cost_justification])
    if FORBIDDEN_HYPE_RE.search(all_candidate_text):
        errs.append(
            f"{pid}: fails criterion 7 (contains prohibited overclaim / confirmation / 'CellGemma-ready' wording)"
        )

    return errs


def load_and_validate_seed(
    seed_path: pathlib.Path = SEED_PATH,
    cat: dict[str, dict[str, Any]] | None = None,
) -> tuple[list[dict[str, Any]], list[str]]:
    """Load `seed/wetlab_candidates.json` and validate every row against the catalog.

    An empty candidate list (`"candidates": []`) is valid and returns `([], [])`.
    """
    if not seed_path.exists():
        return [], [f"seed file not found: {seed_path}"]
    try:
        raw = json.loads(seed_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return [], [f"invalid JSON in {seed_path}: {exc}"]

    if not isinstance(raw, dict) or not isinstance(raw.get("candidates"), list):
        return [], [f"{seed_path}: root must be an object with a 'candidates' array"]

    problems = cat if cat is not None else catalog()
    rows: list[dict[str, Any]] = []
    errs: list[str] = []
    seen: set[str] = set()

    for idx, row in enumerate(raw["candidates"]):
        if not isinstance(row, dict):
            errs.append(f"candidates[{idx}]: expected object")
            continue
        pid = str(row.get("problem_id") or "").strip()
        if pid:
            if pid in seen:
                errs.append(f"{pid}: duplicate problem_id in seed table")
                continue
            seen.add(pid)
        prob = problems.get(pid) if pid else None
        row_errs = evaluate_wetlab_candidate(prob, row)
        if row_errs:
            errs.extend(row_errs)
        else:
            rows.append(row)

    return rows, errs


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate seed/wetlab_candidates.json against strict wet-lab readiness criteria."
    )
    parser.add_argument(
        "--seed",
        type=pathlib.Path,
        default=SEED_PATH,
        help="Path to wet-lab candidates seed JSON (default: seed/wetlab_candidates.json).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit non-zero if any row fails criteria (default behavior).",
    )
    args = parser.parse_args(argv)
    rows, errs = load_and_validate_seed(args.seed)
    if errs:
        for err in errs:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    print(f"OK: {len(rows)} wet-lab candidate(s) validated in {args.seed.name}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
