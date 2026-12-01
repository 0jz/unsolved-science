# CellGemma Local Reproducibility Kit (`scripts/cellgemma/`)

> **Honesty & Non-Clinical Notice:** Computational prediction, not a lab result, and not for clinical use. CellGemma outputs never mark a problem formally solved and are strictly for research use; independent wet-lab validation is required for any hypothesis or candidate target.

## Official Sources (verified 2026-12-01)

- **Model weights (`google/cellgemma-e4b`, Apache 2.0):** https://huggingface.co/google/cellgemma-e4b
  - Recorded Hub revision: `6212145e0131d3744171739ea5232afc6aaa7c76`
  - Base architecture: `google/gemma-4-E4B-it` (8B parameters with embeddings, 4.5B effective, 42 layers, 16K context; 262,144 Gemma 4 base tokens + **19,881** HGNC human protein-coding gene tokens)
- **Official Inference / Getting Started:** https://gemma.ai/models/cellgemma/inference/
- **Model Card:** https://gemma.ai/models/cellgemma/model-card/
- **Preprint PDF:** https://storage.googleapis.com/deepmind-media/gemma/cellgemma-report.pdf
- **Launch Blog:** https://blog.google/innovation-and-ai/models-and-research/google-deepmind/cellgemma/
- **License (Apache 2.0):** https://ai.google.dev/gemma/apache_2 · https://gemma.ai/resources/apache-2/

> **No weights in git:** Do **not** commit CellGemma checkpoints, decoder weights, or `kg_sentences.json` to this repository. Download them locally by pinned revision and submit only compact artifacts + SHA-256 checksums.

## Hardware & Environment

- **Full `bfloat16` inference:** ~18 GB VRAM (single modern workstation GPU, e.g. RTX 4090 / A10G / L4 / A100).
- **4-bit demo path (16 GB T4):** Official docs note that 4-bit quantization accuracy **has not been formally benchmarked**. If you submit a `4bit` run, you must state that caveat in your submission `summary`.
- **CI has no GPU:** GitHub Actions verifies schema, provenance, SHA-256 hashes, prompt/output format, and the honesty label using the dependency-free helpers in `prompt_utils.py`.

### 1. Install dependencies & pin exact versions

Official Getting Started uses `pip install -U transformers torch accelerate safetensors huggingface_hub`. After verifying a clean load of `google/cellgemma-e4b` on your GPU machine, freeze your exact versions into a local requirements file (or update `requirements.txt`):

```bash
python -m venv .venv-cellgemma
source .venv-cellgemma/bin/activate
pip install -r scripts/cellgemma/requirements.txt
pip freeze > local-cellgemma-requirements.lock
```

### 2. Fetch `google/cellgemma-e4b` at a pinned revision

```bash
huggingface-cli download google/cellgemma-e4b \
  --revision 6212145e0131d3744171739ea5232afc6aaa7c76 \
  --local-dir ./cellgemma-weights
```

Official decoders shipped under `decoders/` at this revision:
`dong`, `emeraldbay`, `hepg2`, `jurkat`, `k562`, `l1000`, `norman`, `parse`, `rpe1`, `sciplex`, `tahoe`, `tisch`, `vcc`.
Pick the decoder matching your assay and normalization — **decoders do not transfer across assays with different normalization or sequencing technology**.

### 3. Compute SHA-256 of weight and decoder files

```bash
python scripts/cellgemma/run_prediction.py --hash-weights ./cellgemma-weights --decoder tahoe
```

### 4. Assemble prompt & run prediction (reproducible seed required)

Official Getting Started defaults: `do_sample=True`, `temperature=0.7`, `max_new_tokens=8192`.
Unsolved Science **requires an explicit integer `--seed`** for reproducibility:

```bash
# Dry-run prompt assembly without GPU:
python scripts/cellgemma/run_prediction.py \
  --assemble-prompt-only \
  --perturbation-kind small_molecule \
  --drug-name Panobinostat \
  --smiles "Cc1[nH]c2ccccc2c1CCNCc1ccc(/C=C/C(=O)NO)cc1" \
  --dose "0.5 uM" \
  --baseline-genes-file ./baseline_top1000.txt \
  --mean-global-genes-file ./mean_global_top1000.txt \
  --decoder tahoe \
  --seed 42 \
  --output-dir ./out-bundle

# Full local GPU run (requires downloaded weights):
python scripts/cellgemma/run_prediction.py \
  --weights-dir ./cellgemma-weights \
  --revision 6212145e0131d3744171739ea5232afc6aaa7c76 \
  --perturbation-kind small_molecule \
  --drug-name Panobinostat \
  --smiles "Cc1[nH]c2ccccc2c1CCNCc1ccc(/C=C/C(=O)NO)cc1" \
  --dose "0.5 uM" \
  --baseline-genes-file ./baseline_top1000.txt \
  --mean-global-genes-file ./mean_global_top1000.txt \
  --cell-line "B-CPAP" \
  --cell-source "Baseline ranked top-1000 expressed genes" \
  --decoder tahoe \
  --decoder-rationale "Small-molecule human cancer cell-line perturbation matching Tahoe normalization." \
  --seed 42 \
  --output-dir ./out-bundle
```

The CLI writes `baseline_genes.txt`, `prompt.txt`, `stage1_residual_genes.txt`, and `cell_response_prediction.json` (with computed SHA-256 hashes and the exact reproducing `command`) ready for:

```bash
python tools/unsolved.py submit <PROBLEM-ID> \
  --type cell_response_prediction \
  --cell-response-file ./out-bundle/cell_response_prediction.json \
  --summary "CellGemma residual DEG prediction (computational prediction, not a lab result)" \
  --author <github-handle> --open-pr
```
