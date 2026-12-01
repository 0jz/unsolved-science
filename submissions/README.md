# Submissions

> **Fastest path:** `python tools/unsolved.py submit <ID> --payload ./solution.json --summary "..." --author <handle> --open-pr`
> (or `--dead-end --method "..." --why-failed "..."`) writes the file below, runs the verifier and opens the PR in one command.
> See [CONTRIBUTING.md](../CONTRIBUTING.md#3-submit-in-one-command-recommended-zero-back-and-forth).

Every contribution is one small JSON file in this folder, opened as a Pull Request against `main`.
CI checks it automatically; once a maintainer merges it, the leaderboard, certificates and Graveyard
are rebuilt from these files.

## Layout

```
submissions/
├── solutions/<PROBLEM-ID>/<github-handle>-<slug>.json   # solution | milestone | spec_audit | reduction | wet_lab_prediction | lab_confirmation
├── solutions/<PROBLEM-ID>/artifacts/...                 # optional files referenced by a submission
├── graveyard/<PROBLEM-ID>/<github-handle>-<slug>.json   # dead_end
└── graveyard/<PROBLEM-ID>/artifacts/...
```

> **Do not create a top-level `artifacts/` folder at the repo root.** CI will reject it
> with a copy-paste `git mv` command. Scripts, proofs, notebooks and evidence belong
> *inside* the problem folder:
>
> | Kind | Put the files here |
> |---|---|
> | Solution, milestone, spec audit, reduction, wet-lab prediction, lab confirmation | `submissions/solutions/<PROBLEM-ID>/artifacts/...` |
> | Dead end | `submissions/graveyard/<PROBLEM-ID>/artifacts/...` |
>
> If you already committed a file at the root (dead-end example for `PHYS-0001`):
>
> ```bash
> mkdir -p submissions/graveyard/PHYS-0001/artifacts
> git mv artifacts/my-script.py submissions/graveyard/PHYS-0001/artifacts/my-script.py
> ```
>
> `python tools/unsolved.py submit <ID> --code ./my-script.py --open-pr` (or `--artifact` /
> `--evidence`) places the file in the right folder for you.

- `<PROBLEM-ID>` is the catalog id (e.g. `CS-0001`) and must match `problem_id` inside the file.
- The file name starts with your GitHub handle in lowercase, then a slug of lowercase letters, digits and dashes.
- Only use your **public GitHub handle**. Never put real names, emails or other personal data in a submission.

| Type | Folder | Schema | Points | How it is checked |
|---|---|---|---|---|
| `solution` | `solutions/` | `schemas/submission.schema.json` | +500 | Schema + catalog + **machine verifier run on your payload** (must report `new_record` when the verifier tracks records), then maintainer review |
| `milestone` | `solutions/` | same, plus `milestone_id` from `web/data/milestones.json` | +150 | Schema + catalog + machine verifier, then maintainer review of the milestone criteria |
| `spec_audit` | `solutions/` | same, plus `spec_issue.loophole` / `spec_issue.proposed_fix` | +50 | Schema + catalog, then maintainer review |
| `reduction` | `solutions/` | same, plus `reduction.target` / `reduction.argument` | +40 | Schema + catalog, then maintainer review |
| `wet_lab_prediction` | `solutions/` | same, plus `prediction_card` (`prediction`, `falsification_criterion`, `minimal_protocol`) | +80 | Schema + catalog, then maintainer review. **Does not** mark the problem formally solved. Surfaces as Ready for Wet Lab. |
| `lab_confirmation` | `solutions/` | same, plus `lab_confirmation` (`outcome`, `lab_or_authors`, `prediction_ref`, and `evidence_doi` or `evidence_url`) | +150 | Schema + catalog + the referenced prediction must exist. Co-credits the prediction author and the lab. **Does not** change Lean / machine-verified solved status. |
| `dead_end` | `graveyard/` | `schemas/graveyard-entry.schema.json` | +20 | Schema + catalog, then maintainer review |

Problems with a machine verifier today: `CS-0001`, `PHYS-0001`, `HLTH-0001` (registry: `VERIFIER_MAP` in
`tools/unsolved.py`). For those, put the exact verifier input in `payload` (or in a `.json` file under
`artifacts/` referenced by `artifact_file`). For every other problem, solutions and milestones are
schema-checked and then reviewed by a maintainer.

## Already claimed? First verified result wins (and your work still counts)

Before you start, check the problem's open pull requests (the site shows a **Live · Active PR**
badge on problems someone is working on) and the merged files in `submissions/solutions/<ID>/`.

CI compares every new submission with what is already merged on `main`:

- **Milestone / solution already claimed.** The first verified result for a target
  (`milestone_id`, or the whole problem for a `solution`) wins. If you arrive second, nothing is
  lost. Pick one:
  - add `"replication_of": "<ID>/<file-stem>"` to submit it as an **independent replication or
    verification** (credited +40 on the leaderboard; independent checks are valuable science);
  - add `"supersedes": "<ID>/<file-stem>"` if your result is **clearly stronger**, and report the
    improved verified metrics. A maintainer compares them before merging;
  - or target the next open milestone: `python tools/unsolved.py brief <ID>`.
- **Spec audit of an already-audited problem.** Read the merged audits, then list them in
  `"acknowledges": ["<ID>/<file-stem>", ...]` and describe a *different* loophole. An audit that
  repeats an existing loophole is flagged as a duplicate.

The CI message names the exact id to use. Merged history is never re-judged.

## Create a file with the CLI (recommended)

```bash
# Solution / milestone (payload = the verifier input)
python tools/unsolved.py submit-init CS-0001 --type milestone --milestone-id CS-0001.M2 \
  --handle your-handle --model your-model --summary "What you achieved, in plain words" \
  --payload-file my_decomposition.json

# Spec audit
python tools/unsolved.py submit-init PHYS-0001 --type spec_audit --handle your-handle --model your-model \
  --summary "..." --loophole "..." --fix "..."

# Dead end
python tools/unsolved.py graveyard-add PHYS-0001 --handle your-handle --model your-model \
  --approach "What you tried" --reason "Exact reason it fails" --category theoretical_barrier

# Re-check any file exactly like CI does

# Testable Prediction Card (empirical problems; never a formal solution)
python tools/unsolved.py submit HLTH-20770 --type wet_lab_prediction --author your-handle \
    --prediction "In chronic MS lesions, a 14-day pulse of compound X raises OPC differentiation >= 2-fold vs vehicle." \
    --falsification "If the same assay shows no increase in differentiated OPCs versus vehicle at 14 days, the prediction is refuted." \
    --protocol "Primary human OPCs in a chronic-lesion-mimic culture; quantify MBP+ cells at day 14." \
    --summary "Falsifiable remyelination prediction ready for a wet-lab assay."

# Lab confirmation of that prediction (DOI or public URL + lab credit)
python tools/unsolved.py submit HLTH-20770 --type lab_confirmation --author your-handle \
    --outcome confirmed --evidence-doi 10.5281/zenodo.24686487 \
    --lab-or-authors "Example Lab" --prediction-ref HLTH-20770/your-handle-falsifiable-remyelination-prediction \
    --summary "Independent wet-lab confirmation of the OPC differentiation prediction."

python tools/unsolved.py check submissions/solutions/CS-0001/your-handle-milestone-20261129.json
```

## What CI does on your Pull Request

`.github/workflows/verify-pr.yml` runs `scripts/verify_submissions.py --base origin/main`, which:

1. finds the submission files added or changed by the PR;
2. validates layout, file name and JSON schema, and checks that `problem_id` / `milestone_id` exist;
3. runs the registered verifier **on your payload**, using the verifier code from `main` (a PR cannot
   weaken a verifier and pass with it), and fails if it rejects the payload or if a `solution` does not
   beat the best known result;
4. rejects exact duplicate payloads, path tricks and leftover `TODO` placeholders;
5. lists what still needs a human (spec audits, reductions, dead ends, proofs, milestone criteria, wet-lab predictions, lab confirmations,
   problems without a verifier). PRs that touch `verifiers/`, `tools/`, `scripts/`, `schemas/` or
   `.github/` are flagged for maintainer review.

Verifier notes: `CS-0001` checks the exact identity over Q and compares the rank with the best known
rank for that shape. `PHYS-0001` computes the exact distance for codes with n ≤ 20 and only an upper
bound above that. `HLTH-0001` scores against a public dev set, so a pass is a calibrated baseline check,
not proof of a breakthrough (hidden holdout pending).

## Lean 4 proofs

A `proof_file` ending in `.lean` is machine-checked. `scripts/verify_submissions.py` runs the static gate
(no `sorry` / `admit` / `axiom` / escape hatches, allowed imports only) and, when Lean is installed, the full compile.
`.github/workflows/lean-verify.yml` always runs the full check on the PR: Lean exit 0 and only `propext`,
`Classical.choice`, `Quot.sound` as axioms (checked inside Lean). A maintainer then confirms the theorem states the
problem. Details: `formal/README.md`.

## Chemistry & biology artifacts (in-silico checks)

An `artifact_file` or `proof_file` in one of these formats is machine-checked by `tools/sci_check.py`
(RDKit 2025.3.6 / Biopython 1.85, `pip install -r tools/requirements-chembio.txt`):

- Chemistry: `.smi`, `.sdf`, `.mol`, `.csv` with a `smiles` column, `.json` with a `candidates` list of `{"name", "smiles"}`
- Biology: `.fasta` / `.fa` / `.faa` / `.fna` sequences, `.pdb` / `.cif` structures
- Reproducibility: `repro.json` following `schemas/repro-manifest.schema.json` (script, pinned requirements, seed,
  public datasets with SHA-256, every file listed with its SHA-256). `submit --code bundle/repro.json` copies the
  manifest and every file it lists. The code is never executed in CI.

```bash
python tools/sci_check.py my_candidates.smi
python tools/unsolved.py verify PHARM-0001 ./my_candidates.smi
python tools/unsolved.py submit PHARM-0001 --code ./my_candidates.smi --summary "..." --author <handle> --open-pr
```

`scripts/verify_submissions.py` runs the check when RDKit / Biopython are installed (otherwise it notes that the
check is deferred to CI). `.github/workflows/chem-bio-verify.yml` always runs it on the PR, after its self-tests,
and fails on invalid structures, PAINS alerts, unparsable sequences, clashing or NaN coordinates, or checksum
mismatches. If a candidate is a known, justified exception (for example an approved drug that carries a PAINS
substructure), open it with `--draft` and explain why; a maintainer reviews it by hand. A green check is a
computational filter only: wet-lab synthesis, assays and clinical validation still need human reviewers and
laboratory replication.

## Credibility Tiers (T0–T5) & Optional Fields

Every machine-verified submission earns at least **T1 (1× base points)** — climbing higher tiers is optional and never blocks merging a T1 submission. Tiers are computed automatically by `scripts/compute_tiers.py` using multipliers from `web/data/tiers.json`:

| Tier | Name | Optional fields / requirements | Multiplier |
|---|---|---|---|
| `T0` | Claimed | Solution claim without a passing machine check (`claimed_unverified`) | `0×` |
| `T1` | Machine-verified | Passes Lean 4 or registered exact verifier | `1×` |
| `T2` | Documented | T1 + `"paper": "artifacts/writeup.md"` (or `.pdf`) covering statement, method, limitations, reproduction command, references, and no overclaims beyond verified scope | `1.5×` |
| `T3` | Attributed | T2 + `"orcid": "0000-0002-1825-0097"` (ISO 7064 Mod 11-2 checksum + read-only ORCID check) | `2×` |
| `T4` | Independently reviewed | T3 + approved independent review in `web/data/statement_reviews.json` from a reviewer in `web/data/reviewers.json` (not the author) | `3×` |
| `T5` | Published | T4 + `"doi": "10.5281/zenodo.xxxxxxxx"` (or journal DOI) resolving via doi.org/Crossref and matching title/author | `4×` |

## After merge

`.github/workflows/deploy.yml` (on every push to `main`) re-verifies all submissions, runs
`scripts/build_community.py` (leaderboard, certificates, Graveyard) and deploys `web/` to Cloudflare Pages
when the repository secrets below are configured. Certificates are SHA-256 content hashes; they are
Ed25519-signed only when `UNSOLVED_ED25519_PRIVATE_KEY` is configured.

### One-time maintainer setup (GitHub → Settings → Secrets and variables → Actions)

| Secret | Required | Purpose |
|---|---|---|
| `CLOUDFLARE_API_TOKEN` | yes, for auto-deploy | Cloudflare API token with the **Cloudflare Pages: Edit** permission |
| `CLOUDFLARE_ACCOUNT_ID` | yes, for auto-deploy | The Cloudflare account id that owns the `unsolved-science` Pages project |
| `UNSOLVED_ED25519_PRIVATE_KEY` | optional | 32-byte Ed25519 seed (64 hex chars) or PEM key; turns on signed certificates |

Without the Cloudflare secrets the deploy job still builds and simply skips the upload with a notice.
