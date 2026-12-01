#!/usr/bin/env python3
"""Dependency-free CI validator for `cell_response_prediction` submissions.

Verifies provenance, pinned revision, SHA-256 checksums, path confinement under
`artifacts/`, Stage 1 residual DEG token shape (`+GENE` / `-GENE`), optional
Stage 2 expression/LFC finite numeric alignment, perturbation-kind requirements,
4-bit caveat, and the mandatory honesty label.

CI has no GPU and never downloads 8B model weights: passing this checker proves
provenance and format validity, NOT experimental truth or GPU re-execution.
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
import re
from typing import Any

HONESTY_LABEL = "Computational prediction, not a lab result, and not for clinical use."
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
MUTABLE_REVISIONS = frozenset({"main", "master", "latest", "head", "trunk", "default"})
STAGE1_TOKEN_RE = re.compile(r"^[+-][A-Z0-9][A-Z0-9._-]{0,31}$")
GENE_SYMBOL_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,31}$")

# Official Hugging Face decoders shipped in google/cellgemma-e4b (verified 2026-12-01).
OFFICIAL_CELLGEMMA_DECODERS = frozenset({
    "dong",
    "emeraldbay",
    "hepg2",
    "jurkat",
    "k562",
    "l1000",
    "norman",
    "parse",
    "rpe1",
    "sciplex",
    "tahoe",
    "tisch",
    "vcc",
    "none",
})


def file_sha256(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_artifact(submission_dir: pathlib.Path, relpath: str) -> pathlib.Path | None:
    """Resolve `relpath` strictly inside `<submission_dir>/artifacts/` (no path traversal)."""
    if not relpath or relpath.startswith("/") or "\\" in relpath:
        return None
    parts = pathlib.PurePosixPath(relpath).parts
    if any(p in ("", ".", "..") for p in parts) or parts[0] != "artifacts":
        return None
    art_root = (submission_dir / "artifacts").resolve()
    target = (submission_dir / relpath).resolve()
    try:
        target.relative_to(art_root)
    except ValueError:
        return None
    return target


def parse_stage1_tokens(raw_text: str) -> tuple[list[str], list[str]]:
    """Parse Stage 1 ranked residual gene tokens (`+GENE` / `-GENE`), rejecting prose."""
    text = str(raw_text or "").strip()
    if not text:
        return [], ["stage1 residual gene output is empty"]
    tokens = text.split()
    if not tokens:
        return [], ["stage1 residual gene output contains no tokens"]
    bad = [tok for tok in tokens if not STAGE1_TOKEN_RE.fullmatch(tok)]
    if bad:
        sample = ", ".join(repr(b) for b in bad[:5])
        return [], [
            f"stage1 output must contain only ranked residual gene tokens (+GENE / -GENE, e.g. +GPNMB -MYC); "
            f"rejected token(s): {sample}"
        ]
    return tokens, []


def validate_stage2_payload(raw_text: str) -> list[str]:
    """Validate optional Stage 2 ExpressionDecoder JSON (matching gene count & finite numbers)."""
    errs: list[str] = []
    try:
        obj = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        return [f"stage2_expression_file is not valid JSON: {exc}"]
    if not isinstance(obj, dict):
        return ["stage2_expression_file must be a JSON object"]
    genes = obj.get("genes")
    if not isinstance(genes, list) or not genes or not all(isinstance(g, str) and g.strip() for g in genes):
        return ["stage2_expression_file must include a non-empty string list 'genes'"]
    n = len(genes)
    vector_keys = [k for k in ("predicted_expression", "lfc", "residual_delta", "baseline_expression") if k in obj]
    if not vector_keys:
        return ["stage2_expression_file must include at least one numeric vector ('predicted_expression' or 'lfc')"]
    for key in vector_keys:
        vec = obj[key]
        if not isinstance(vec, list):
            errs.append(f"stage2_expression_file.{key} must be a list")
            continue
        if len(vec) != n:
            errs.append(f"stage2_expression_file.{key} length ({len(vec)}) does not match genes length ({n})")
            continue
        for idx, val in enumerate(vec):
            if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(float(val)):
                errs.append(f"stage2_expression_file.{key}[{idx}] must be a finite number")
                break
    return errs


def _validate_single_perturbation(
    pert: dict[str, Any],
    submission_dir: pathlib.Path,
    prefix: str,
) -> list[str]:
    errs: list[str] = []
    kind = str(pert.get("kind") or "").strip()
    if kind == "small_molecule":
        if not (str(pert.get("drug_name") or "").strip() or str(pert.get("drug_id") or "").strip()):
            errs.append(f"{prefix}: small_molecule perturbation requires drug_name or drug_id")
        if not str(pert.get("smiles") or "").strip():
            errs.append(f"{prefix}: small_molecule perturbation requires SMILES ('smiles')")
        if not str(pert.get("dose") or "").strip():
            errs.append(f"{prefix}: small_molecule perturbation requires concentration/dose with units ('dose')")
    elif kind in ("crispr", "cytokine"):
        sym = str(pert.get("gene_symbol") or "").strip()
        if not sym or not GENE_SYMBOL_RE.fullmatch(sym):
            errs.append(f"{prefix}: {kind} perturbation requires a valid gene_symbol")
        kg_file = str(pert.get("kg_sentence_file") or "").strip()
        kg_sha = str(pert.get("kg_sentence_sha256") or "").strip()
        if not kg_file and not kg_sha:
            errs.append(f"{prefix}: {kind} perturbation requires kg_sentence_file or kg_sentence_sha256")
        if kg_sha and not SHA256_RE.fullmatch(kg_sha):
            errs.append(f"{prefix}: kg_sentence_sha256 must be 64 lowercase hex characters")
        if kg_file:
            target = resolve_artifact(submission_dir, kg_file)
            if target is None:
                errs.append(f"{prefix}: kg_sentence_file '{kg_file}' must stay inside artifacts/")
            elif not target.is_file():
                errs.append(f"{prefix}: kg_sentence_file not found: {kg_file}")
            elif kg_sha and file_sha256(target) != kg_sha:
                errs.append(f"{prefix}: kg_sentence_sha256 mismatch for {kg_file}")
    elif kind == "clinical_treatment":
        if not str(pert.get("treatment_name") or "").strip():
            errs.append(f"{prefix}: clinical_treatment perturbation requires treatment_name")
    elif kind == "combinatorial":
        items = pert.get("items")
        if not isinstance(items, list) or len(items) < 2:
            errs.append(f"{prefix}: combinatorial perturbation requires at least 2 items")
        else:
            for idx, sub in enumerate(items):
                if not isinstance(sub, dict):
                    errs.append(f"{prefix}.items[{idx}]: must be an object")
                else:
                    errs.extend(_validate_single_perturbation(sub, submission_dir, f"{prefix}.items[{idx}]"))
    else:
        errs.append(f"{prefix}: unsupported perturbation kind {kind!r}")
    return errs


def check_cell_response(
    submission_path: pathlib.Path,
    data: dict[str, Any],
) -> tuple[list[str], list[str]]:
    """Validate a `cell_response_prediction` submission. Returns (errors, human_review_notes)."""
    errs: list[str] = []
    notes: list[str] = []
    crp = data.get("cell_response_prediction")
    if not isinstance(crp, dict):
        return ["cell_response_prediction object is required"], []

    sub_dir = submission_path.parent
    model_id = str(crp.get("model_id") or "").strip()
    revision = str(crp.get("revision") or "").strip()
    if not revision or revision.lower() in MUTABLE_REVISIONS:
        errs.append(f"cell_response_prediction.revision must be a pinned git SHA or immutable tag (got {revision!r})")

    # Weights list + SHA-256 format
    weights = crp.get("weights")
    if not isinstance(weights, list) or not weights:
        errs.append("cell_response_prediction.weights must list at least one weight artifact with sha256")
    else:
        for idx, w in enumerate(weights):
            if not isinstance(w, dict):
                errs.append(f"cell_response_prediction.weights[{idx}] must be an object")
                continue
            sha = str(w.get("sha256") or "")
            if not SHA256_RE.fullmatch(sha):
                errs.append(f"cell_response_prediction.weights[{idx}].sha256 must be 64 lowercase hex characters")

    # Official CellGemma provenance check
    decoder_name = str(crp.get("decoder_name") or "").strip()
    if model_id == "google/cellgemma-e4b":
        lic = str(crp.get("license") or "Apache-2.0").strip()
        if lic.lower() not in ("apache-2.0", "apache 2.0"):
            errs.append(f"google/cellgemma-e4b license must be Apache-2.0 (got {lic!r})")
        if decoder_name.lower() not in OFFICIAL_CELLGEMMA_DECODERS:
            errs.append(
                f"google/cellgemma-e4b decoder_name {decoder_name!r} is not in official Hub decoders "
                f"({', '.join(sorted(OFFICIAL_CELLGEMMA_DECODERS))})"
            )

    # Cell baseline genes artifact
    cell = crp.get("cell") if isinstance(crp.get("cell"), dict) else {}
    baseline_rel = str(cell.get("baseline_genes_file") or "")
    baseline_target = resolve_artifact(sub_dir, baseline_rel)
    if baseline_target is None:
        errs.append(f"cell_response_prediction.cell.baseline_genes_file '{baseline_rel}' must stay inside artifacts/")
    elif not baseline_target.is_file():
        errs.append(f"cell_response_prediction.cell.baseline_genes_file not found: {baseline_rel}")
    else:
        base_tokens = baseline_target.read_text(encoding="utf-8", errors="replace").split()
        if not base_tokens:
            errs.append(f"cell_response_prediction.cell.baseline_genes_file '{baseline_rel}' is empty")

    # Perturbation validation
    pert = crp.get("perturbation")
    if isinstance(pert, dict):
        errs.extend(_validate_single_perturbation(pert, sub_dir, "cell_response_prediction.perturbation"))
    else:
        errs.append("cell_response_prediction.perturbation must be an object")

    # Sampling seed & bounds
    sampling = crp.get("sampling") if isinstance(crp.get("sampling"), dict) else {}
    seed = sampling.get("seed")
    if isinstance(seed, bool) or not isinstance(seed, int) or seed < 0:
        errs.append("cell_response_prediction.sampling.seed must be a non-negative integer")
    max_tok = sampling.get("max_new_tokens")
    if isinstance(max_tok, bool) or not isinstance(max_tok, int) or max_tok < 1:
        errs.append("cell_response_prediction.sampling.max_new_tokens must be a positive integer")

    # Command
    if not str(crp.get("command") or "").strip():
        errs.append("cell_response_prediction.command is required")

    # Environment + 4-bit caveat
    env = crp.get("environment") if isinstance(crp.get("environment"), dict) else {}
    dtype = str(env.get("dtype") or "").strip().lower()
    if dtype == "4bit":
        summary_low = str(data.get("summary") or "").lower()
        if "4-bit" not in summary_low and "4bit" not in summary_low:
            errs.append(
                "4bit dtype requires noting in 'summary' that 4-bit quantization accuracy has not been formally benchmarked"
            )

    # Honesty label
    if crp.get("honesty_label") != HONESTY_LABEL:
        errs.append(f"cell_response_prediction.honesty_label must equal {HONESTY_LABEL!r}")

    # Outputs: Stage 1 + optional Stage 2 + SHA-256 match
    outputs = crp.get("outputs") if isinstance(crp.get("outputs"), dict) else {}
    s1_rel = str(outputs.get("stage1_residual_genes_file") or "")
    s1_sha = str(outputs.get("stage1_residual_genes_sha256") or "")
    if not SHA256_RE.fullmatch(s1_sha):
        errs.append("cell_response_prediction.outputs.stage1_residual_genes_sha256 must be 64 lowercase hex characters")
    s1_target = resolve_artifact(sub_dir, s1_rel)
    if s1_target is None:
        errs.append(f"cell_response_prediction.outputs.stage1_residual_genes_file '{s1_rel}' must stay inside artifacts/")
    elif not s1_target.is_file():
        errs.append(f"cell_response_prediction.outputs.stage1_residual_genes_file not found: {s1_rel}")
    else:
        actual = file_sha256(s1_target)
        if SHA256_RE.fullmatch(s1_sha) and actual != s1_sha:
            errs.append(
                f"stage1_residual_genes_sha256 mismatch for {s1_rel}: expected {s1_sha}, got {actual}"
            )
        _toks, tok_errs = parse_stage1_tokens(s1_target.read_text(encoding="utf-8", errors="replace"))
        errs.extend(tok_errs)

    s2_rel = str(outputs.get("stage2_expression_file") or "").strip()
    s2_sha = str(outputs.get("stage2_expression_sha256") or "").strip()
    if s2_rel or s2_sha:
        if not (s2_rel and s2_sha):
            errs.append("stage2_expression_file and stage2_expression_sha256 must be provided together")
        else:
            if not SHA256_RE.fullmatch(s2_sha):
                errs.append("stage2_expression_sha256 must be 64 lowercase hex characters")
            s2_target = resolve_artifact(sub_dir, s2_rel)
            if s2_target is None:
                errs.append(f"stage2_expression_file '{s2_rel}' must stay inside artifacts/")
            elif not s2_target.is_file():
                errs.append(f"stage2_expression_file not found: {s2_rel}")
            else:
                actual2 = file_sha256(s2_target)
                if SHA256_RE.fullmatch(s2_sha) and actual2 != s2_sha:
                    errs.append(f"stage2_expression_sha256 mismatch for {s2_rel}: expected {s2_sha}, got {actual2}")
                errs.extend(validate_stage2_payload(s2_target.read_text(encoding="utf-8", errors="replace")))

    if not errs:
        notes.append(
            f"{HONESTY_LABEL} Provenance, hashes, and output shape verified for "
            f"{model_id}@{revision[:12]} (CI has no GPU and did not re-run model inference). "
            "Never marks an empirical problem formally solved."
        )
    return errs, notes
