#!/usr/bin/env python3
"""Local CellGemma reproducibility CLI for Unsolved Science.

Assembles the official CellGemma prompt, optionally executes local GPU inference
when downloaded weights are present, writes the schema-shaped artifact bundle,
and prints the exact `command` and SHA-256 hashes for `cell_response_prediction`.

Never downloads 8B weights automatically in CI; exits cleanly with instructions
when `--weights-dir` is absent or missing safetensors files.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import shlex
import sys
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import prompt_utils as pu  # noqa: E402

REQUIRED_WEIGHT_SHARDS = (
    "model-00001-of-00003.safetensors",
    "model-00002-of-00003.safetensors",
    "model-00003-of-00003.safetensors",
)


def compute_weight_hashes(weights_dir: pathlib.Path, decoder: str) -> list[dict[str, str]]:
    """Compute SHA-256 hashes for base weight shards and the chosen decoder."""
    if not weights_dir.is_dir():
        raise FileNotFoundError(
            f"Weights directory not found: {weights_dir}\n"
            f"Download google/cellgemma-e4b locally first:\n"
            f"  huggingface-cli download {pu.OFFICIAL_MODEL_ID} "
            f"--revision {pu.OFFICIAL_REVISION} --local-dir {weights_dir}"
        )
    entries: list[dict[str, str]] = []
    missing: list[str] = []
    targets = list(REQUIRED_WEIGHT_SHARDS)
    if decoder and decoder.lower() != "none":
        targets.append(f"decoders/{decoder}/model.safetensors")
        targets.append(f"decoders/{decoder}/mean_delta_global.json")
    for rel in targets:
        p = weights_dir / rel
        if not p.is_file():
            missing.append(rel)
        else:
            entries.append({"path": rel, "sha256": pu.sha256_file(p)})
    if missing:
        raise FileNotFoundError(
            f"Missing required CellGemma artifact(s) in {weights_dir}: {', '.join(missing)}\n"
            f"Fetch pinned revision {pu.OFFICIAL_REVISION} with huggingface-cli download."
        )
    return entries


def _read_gene_list(path: pathlib.Path) -> list[str]:
    if not path.is_file():
        raise FileNotFoundError(f"Gene list file not found: {path}")
    return pu.normalize_ranked_genes(path.read_text(encoding="utf-8").splitlines())


def _build_perturbation(args: argparse.Namespace) -> tuple[dict[str, Any], str]:
    kind = args.perturbation_kind
    if kind == "small_molecule":
        pert = {
            "kind": "small_molecule",
            "drug_name": args.drug_name,
            "smiles": args.smiles,
            "dose": args.dose,
        }
        text = pu.format_small_molecule_perturbation(args.drug_name, args.smiles, args.dose)
        return pert, text
    if kind in ("crispr", "cytokine"):
        kg_path = pathlib.Path(args.kg_sentence_file) if args.kg_sentence_file else None
        if not kg_path or not kg_path.is_file():
            raise FileNotFoundError(f"{kind} perturbation requires an existing --kg-sentence-file")
        kg_text = kg_path.read_text(encoding="utf-8").strip()
        pert = {
            "kind": kind,
            "gene_symbol": args.gene_symbol.upper(),
            "kg_sentence_sha256": pu.sha256_file(kg_path),
        }
        fmt = pu.format_crispr_perturbation if kind == "crispr" else pu.format_cytokine_perturbation
        return pert, fmt(args.gene_symbol, kg_text)
    if kind == "clinical_treatment":
        pert = {"kind": "clinical_treatment", "treatment_name": args.treatment_name}
        return pert, pu.format_clinical_perturbation(args.treatment_name)
    raise ValueError(f"Unsupported --perturbation-kind: {kind}")


def run_local_inference(
    weights_dir: pathlib.Path,
    prompt: str,
    *,
    seed: int,
    temperature: float,
    max_new_tokens: int,
    do_sample: bool,
    dtype: str,
) -> str:
    """Run Stage 1 inference locally with PyTorch + Transformers (requires GPU + downloaded weights)."""
    try:
        import torch  # type: ignore[import-not-found]
        from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]
    except ImportError as exc:
        raise RuntimeError(
            f"Local inference requires PyTorch + Transformers ({exc}). "
            "Install scripts/cellgemma/requirements.txt on a GPU workstation, "
            "or pass --assemble-prompt-only to verify prompt formatting without a GPU."
        ) from exc

    torch.manual_seed(seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(seed)

    torch_dtype = torch.bfloat16 if dtype == "bfloat16" else (torch.float16 if dtype == "float16" else torch.float32)
    tokenizer = AutoTokenizer.from_pretrained(str(weights_dir), local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(
        str(weights_dir),
        torch_dtype=torch_dtype,
        device_map="auto",
        local_files_only=True,
    )
    inputs = tokenizer(prompt, return_tensors="pt").to(model.device)
    with torch.no_grad():
        gen = model.generate(
            **inputs,
            do_sample=do_sample,
            temperature=temperature if do_sample else None,
            max_new_tokens=max_new_tokens,
        )
    new_tokens = gen[0][inputs["input_ids"].shape[-1]:]
    return tokenizer.decode(new_tokens, skip_special_tokens=True).strip()


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--hash-weights", type=pathlib.Path, default=None, help="Print SHA-256 JSON for weights in DIR and exit")
    ap.add_argument("--weights-dir", type=pathlib.Path, default=None, help="Local directory containing downloaded google/cellgemma-e4b")
    ap.add_argument("--model-id", default=pu.OFFICIAL_MODEL_ID)
    ap.add_argument("--revision", default=pu.OFFICIAL_REVISION)
    ap.add_argument("--decoder", default="tahoe", help="Stage 2 decoder name (e.g. tahoe, k562) or 'none'")
    ap.add_argument("--decoder-rationale", default="Matched to assay and human cell context normalization.")
    ap.add_argument("--perturbation-kind", choices=["small_molecule", "crispr", "cytokine", "clinical_treatment"], default="small_molecule")
    ap.add_argument("--drug-name", default="")
    ap.add_argument("--smiles", default="")
    ap.add_argument("--dose", default="")
    ap.add_argument("--gene-symbol", default="")
    ap.add_argument("--kg-sentence-file", default="")
    ap.add_argument("--treatment-name", default="")
    ap.add_argument("--baseline-genes-file", type=pathlib.Path, default=None)
    ap.add_argument("--mean-global-genes-file", type=pathlib.Path, default=None)
    ap.add_argument("--cell-line", default="unspecified-cell-line")
    ap.add_argument("--cell-source", default="Baseline ranked top-1000 expressed genes")
    ap.add_argument("--seed", type=int, required=False, default=None, help="Required integer RNG seed for reproducibility")
    ap.add_argument("--temperature", type=float, default=0.7)
    ap.add_argument("--max-new-tokens", type=int, default=8192)
    ap.add_argument("--greedy", action="store_true", help="Disable sampling (do_sample=False)")
    ap.add_argument("--dtype", choices=["bfloat16", "float16", "float32", "4bit"], default="bfloat16")
    ap.add_argument("--hardware", default="workstation-gpu")
    ap.add_argument("--output-dir", type=pathlib.Path, default=pathlib.Path("./cellgemma-output"))
    ap.add_argument("--artifact-prefix", default="artifacts/cellgemma-run", help="Relative artifacts/ prefix for submission JSON")
    ap.add_argument("--assemble-prompt-only", action="store_true", help="Assemble and write prompt without loading model weights")
    return ap


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.hash_weights is not None:
        try:
            hashes = compute_weight_hashes(args.hash_weights, args.decoder)
        except FileNotFoundError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        print(json.dumps(hashes, indent=2))
        return 0

    if args.seed is None or args.seed < 0:
        print("error: --seed <non-negative integer> is required for reproducible submissions", file=sys.stderr)
        return 2
    if not args.baseline_genes_file or not args.mean_global_genes_file:
        print("error: --baseline-genes-file and --mean-global-genes-file are required", file=sys.stderr)
        return 2

    try:
        baseline = _read_gene_list(args.baseline_genes_file)
        mean_global = _read_gene_list(args.mean_global_genes_file)
        pert_obj, pert_text = _build_perturbation(args)
        prompt = pu.build_prompt(pert_text, baseline, mean_global)
    except (FileNotFoundError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    out_dir = args.output_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    prompt_path = out_dir / "prompt.txt"
    prompt_path.write_text(prompt, encoding="utf-8")
    base_out = out_dir / "baseline_genes.txt"
    base_out.write_text(" ".join(baseline) + "\n", encoding="utf-8")

    if args.assemble_prompt_only:
        print(f"Wrote prompt ({len(prompt)} chars) to {prompt_path} [sha256={pu.sha256_file(prompt_path)}]")
        print(pu.HONESTY_LABEL)
        return 0

    if args.weights_dir is None:
        print(
            "error: --weights-dir is required for inference (weights are not stored in this repo).\n"
            f"Download pinned revision {args.revision} via:\n"
            f"  huggingface-cli download {args.model_id} --revision {args.revision} --local-dir ./cellgemma-weights\n"
            "Or pass --assemble-prompt-only to test prompt formatting without a GPU.",
            file=sys.stderr,
        )
        return 2

    try:
        weight_hashes = compute_weight_hashes(args.weights_dir, args.decoder)
        raw_stage1 = run_local_inference(
            args.weights_dir,
            prompt,
            seed=args.seed,
            temperature=args.temperature,
            max_new_tokens=args.max_new_tokens,
            do_sample=not args.greedy,
            dtype=args.dtype,
        )
        tokens = pu.parse_stage1_output(raw_stage1)
    except (FileNotFoundError, RuntimeError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    s1_path = out_dir / "stage1_residual_genes.txt"
    s1_path.write_text(" ".join(tokens) + "\n", encoding="utf-8")
    s1_sha = pu.sha256_file(s1_path)
    prefix = args.artifact_prefix.rstrip("/")
    repro_cmd = "python scripts/cellgemma/run_prediction.py " + " ".join(
        shlex.quote(a) for a in (argv if argv is not None else sys.argv[1:])
    )
    bundle = {
        "model_id": args.model_id,
        "revision": args.revision,
        "license": pu.OFFICIAL_LICENSE,
        "weights": weight_hashes,
        "decoder_name": args.decoder,
        "decoder_rationale": args.decoder_rationale,
        "cell": {
            "line_or_type": args.cell_line,
            "source": args.cell_source,
            "baseline_genes_file": f"{prefix}/baseline_genes.txt",
        },
        "perturbation": pert_obj,
        "sampling": {
            "do_sample": not args.greedy,
            "temperature": args.temperature,
            "max_new_tokens": args.max_new_tokens,
            "seed": args.seed,
        },
        "command": repro_cmd,
        "environment": {
            "python_version": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
            "requirements": "scripts/cellgemma/requirements.txt",
            "hardware": args.hardware,
            "dtype": args.dtype,
        },
        "outputs": {
            "stage1_residual_genes_file": f"{prefix}/stage1_residual_genes.txt",
            "stage1_residual_genes_sha256": s1_sha,
        },
        "honesty_label": pu.HONESTY_LABEL,
    }
    meta_path = out_dir / "cell_response_prediction.json"
    meta_path.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {meta_path} ({len(tokens)} residual DEG tokens, sha256={s1_sha})")
    print(pu.HONESTY_LABEL)
    return 0


if __name__ == "__main__":
    sys.exit(main())
