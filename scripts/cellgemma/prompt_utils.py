#!/usr/bin/env python3
"""Dependency-free CellGemma prompt assembly, Stage 1 parser, and SHA-256 helpers.

Importable in CI without a GPU or ML dependencies.
Uses the exact official Getting Started prompt preamble from
https://gemma.ai/models/cellgemma/inference/ (verified 2026-12-01).
"""
from __future__ import annotations

import hashlib
import pathlib
import re
from typing import Any, Iterable

OFFICIAL_MODEL_ID = "google/cellgemma-e4b"
OFFICIAL_REVISION = "6212145e0131d3744171739ea5232afc6aaa7c76"
OFFICIAL_LICENSE = "Apache-2.0"
HONESTY_LABEL = "Computational prediction, not a lab result, and not for clinical use."

# Exact word-for-word preamble from https://gemma.ai/models/cellgemma/inference/
PROMPT_INSTRUCTION = (
    "Examine how the single-cell sample, captured in 'Source:', responds"
    " transcriptionally to the perturbation under the stated experimental"
    " conditions. You are given the dataset-wide average prediction in 'Mean"
    " Global prediction:' and you need to predict the residual from that mean"
    " to the true final expression."
)

STAGE1_TOKEN_RE = re.compile(r"^[+-][A-Z0-9][A-Z0-9._-]{0,31}$")
MAX_TOP_GENES = 1000


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def normalize_ranked_genes(genes: Iterable[str], *, top_k: int = MAX_TOP_GENES) -> list[str]:
    out: list[str] = []
    for raw in genes:
        for tok in str(raw or "").split():
            sym = tok.strip().upper()
            if sym:
                out.append(sym)
            if len(out) >= top_k:
                return out
    return out


def format_small_molecule_perturbation(drug_name: str, smiles: str, dose: str) -> str:
    """Format small-molecule perturbation metadata matching official Getting Started."""
    name = str(drug_name or "").strip()
    sm = str(smiles or "").strip()
    conc = str(dose or "").strip()
    if not name:
        raise ValueError("drug_name is required for small_molecule perturbation")
    if not sm:
        raise ValueError("smiles is required for small_molecule perturbation")
    if not conc:
        raise ValueError("dose/concentration with units is required for small_molecule perturbation")
    return f"Drug name: {name}\nDrug SMILES: {sm}\nConcentration: {conc}"


def format_crispr_perturbation(gene_symbol: str, kg_sentence: str) -> str:
    """Format a CRISPR genetic knockdown using its official kg_sentences.json entry."""
    sym = str(gene_symbol or "").strip().upper()
    sent = str(kg_sentence or "").strip()
    if not sym:
        raise ValueError("gene_symbol is required for crispr perturbation")
    if not sent:
        raise ValueError("kg_sentence (from official kg_sentences.json) is required for crispr perturbation")
    return f"Gene knockdown: {sent}"


def format_cytokine_perturbation(gene_symbol: str, kg_sentence: str) -> str:
    """Format a cytokine perturbation using gene name and official knowledge-graph sentence."""
    sym = str(gene_symbol or "").strip().upper()
    sent = str(kg_sentence or "").strip()
    if not sym:
        raise ValueError("gene_symbol is required for cytokine perturbation")
    if not sent:
        raise ValueError("kg_sentence is required for cytokine perturbation")
    return f"Cytokine: {sym}\n{sent}"


def format_clinical_perturbation(treatment_name: str) -> str:
    """Format a clinical treatment perturbation as plain text."""
    name = str(treatment_name or "").strip()
    if not name:
        raise ValueError("treatment_name is required for clinical_treatment perturbation")
    return f"Clinical treatment: {name}"


def format_combinatorial_perturbation(blocks: list[str]) -> str:
    """Format combinatorial perturbations: write each perturbation in full, one after another."""
    cleaned = [str(b or "").strip() for b in blocks if str(b or "").strip()]
    if len(cleaned) < 2:
        raise ValueError("combinatorial perturbation requires at least 2 formatted perturbation blocks")
    return "\n\n".join(cleaned)


def format_perturbation_spec(pert: dict[str, Any], *, kg_resolver: Any = None) -> str:
    """Format a schema-shaped perturbation dict into official CellGemma prompt text."""
    kind = str(pert.get("kind") or "").strip()
    if kind == "small_molecule":
        return format_small_molecule_perturbation(
            str(pert.get("drug_name") or pert.get("drug_id") or ""),
            str(pert.get("smiles") or ""),
            str(pert.get("dose") or ""),
        )
    if kind == "crispr":
        sym = str(pert.get("gene_symbol") or "")
        sent = str(pert.get("kg_sentence") or "")
        if not sent and callable(kg_resolver):
            sent = str(kg_resolver(sym) or "")
        return format_crispr_perturbation(sym, sent)
    if kind == "cytokine":
        sym = str(pert.get("gene_symbol") or "")
        sent = str(pert.get("kg_sentence") or "")
        if not sent and callable(kg_resolver):
            sent = str(kg_resolver(sym) or "")
        return format_cytokine_perturbation(sym, sent)
    if kind == "clinical_treatment":
        return format_clinical_perturbation(str(pert.get("treatment_name") or ""))
    if kind == "combinatorial":
        items = pert.get("items") or []
        blocks = [format_perturbation_spec(item, kg_resolver=kg_resolver) for item in items]
        return format_combinatorial_perturbation(blocks)
    raise ValueError(f"unsupported perturbation kind: {kind!r}")


def build_prompt(
    perturbation_text: str,
    baseline_genes: Iterable[str],
    mean_global_genes: Iterable[str],
    *,
    top_k: int = MAX_TOP_GENES,
) -> str:
    """Assemble the exact official CellGemma prompt template."""
    pert = str(perturbation_text or "").strip()
    if not pert:
        raise ValueError("perturbation_text must not be empty")
    src = normalize_ranked_genes(baseline_genes, top_k=top_k)
    mean_g = normalize_ranked_genes(mean_global_genes, top_k=top_k)
    if not src:
        raise ValueError("baseline_genes must contain at least one gene symbol")
    if not mean_g:
        raise ValueError("mean_global_genes must contain at least one gene symbol")
    return (
        f"{PROMPT_INSTRUCTION}\n\n"
        f"{pert}\n\n"
        f"Source: {' '.join(src)}\n\n"
        f"Mean Global prediction: {' '.join(mean_g)}\n"
        "Target: "
    )


def parse_stage1_output(raw_text: str) -> list[str]:
    """Parse Stage 1 ranked residual gene tokens (`+GENE` / `-GENE`); reject free-form chat."""
    text = str(raw_text or "").strip()
    if not text:
        raise ValueError("Stage 1 output is empty")
    tokens = text.split()
    bad = [tok for tok in tokens if not STAGE1_TOKEN_RE.fullmatch(tok)]
    if bad:
        raise ValueError(
            "Stage 1 output must be ranked residual gene tokens (+GENE / -GENE), not prose; "
            f"invalid token(s): {', '.join(repr(b) for b in bad[:5])}"
        )
    return tokens
