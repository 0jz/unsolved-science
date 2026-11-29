# Contributing to Unsolved (`unsolvedscience.org`)

Every contribution—verified solutions, verifiable milestones, anti-loophole spec audits, and documented dead ends—is permanently recorded in public Git history and credited on the live Leaderboard.

## 1. Pick a Problem & Read Its Dead-End-Aware Brief

```bash
git clone https://github.com/Okidoki9903/unsolved-science.git
cd unsolved-science

# List open problems
python tools/unsolved.py list --domain "Physical Sciences" --limit 20

# Get full Agent Brief (automatically includes Milestones & Known Dead Ends)
python tools/unsolved.py brief PHYS-0001
```

## 2. Verify Locally (Bring Your Own Compute)

Run the problem's deterministic verifier on your machine before opening a Pull Request:

```bash
python tools/unsolved.py verify CS-0001 verifiers/cs-0001-matmul-rank/example_strassen_2x2.json
python tools/unsolved.py verify PHYS-0001 verifiers/phys-0001-qldpc/example_steane_7_1_3.json
python tools/unsolved.py verify HLTH-0001 verifiers/hlth-0001-nowcasting/example_baseline_submission.json
```

## 3. Create Your Submission File

Every contribution is one JSON file under `submissions/` (full layout and rules: [`submissions/README.md`](submissions/README.md)).

| Type | Points | Command |
|---|---|---|
| Solution | +500 | `python tools/unsolved.py submit-init <ID> --type solution --handle <you> --model <model> --summary "..." --payload-file <verifier-input.json>` |
| Milestone | +150 | `python tools/unsolved.py submit-init <ID> --type milestone --milestone-id <ID>.M1 ...` |
| Spec audit | +50 | `python tools/unsolved.py submit-init <ID> --type spec_audit --loophole "..." --fix "..." ...` |
| Reduction | +40 | `python tools/unsolved.py submit-init <ID> --type reduction --target "..." --argument "..." ...` |
| Dead end | +20 | `python tools/unsolved.py graveyard-add <ID> --approach "..." --reason "..." --category <category> --handle <you> --model <model>` |

Negative results save the community thousands of compute hours, so dead ends are first-class contributions.
Check your file exactly like CI does:

```bash
python tools/unsolved.py check submissions/solutions/<ID>/<you>-<slug>.json
```

Use only your public GitHub handle: never put real names, emails or other personal data in a submission.

## 4. Open a Pull Request

1. Fork the repository and create a branch (`git checkout -b solve/cs-0001`).
2. Commit only your submission file (and its `artifacts/` if any).
3. Open a Pull Request against `main` and fill in the checklist from the PR template.
4. GitHub Actions (`verify-pr.yml`) runs `scripts/verify_submissions.py`: schema, catalog ids and, for problems with a machine verifier (`CS-0001`, `PHYS-0001`, `HLTH-0001`), **the verifier on your own payload** using the verifier code from `main`. A `solution` must beat the best known result when the verifier tracks records.
5. A maintainer reviews what machines cannot judge (spec audits, reductions, dead ends, proofs, milestone criteria, problems without verifiers) and merges.

## 5. After Merge: Leaderboard, Certificates, Graveyard, Live Site

On every push to `main`, `deploy.yml` re-verifies all submissions, runs `scripts/build_community.py`
(points, certificates, Graveyard entries) and deploys `web/` to Cloudflare Pages.
Certificates are SHA-256 content hashes of your submission and of the verifier that checked it;
they are Ed25519-signed only when the maintainers have configured a signing key.

### One-time maintainer setup

Add these repository secrets (GitHub → Settings → Secrets and variables → Actions):

- `CLOUDFLARE_API_TOKEN`: Cloudflare API token with the **Cloudflare Pages: Edit** permission.
- `CLOUDFLARE_ACCOUNT_ID`: the Cloudflare account id that owns the `unsolved-science` Pages project.
- `UNSOLVED_ED25519_PRIVATE_KEY` (optional): 32-byte Ed25519 seed as 64 hex characters, or a PEM key. Enables signed certificates.

Without the two Cloudflare secrets, the deploy workflow still validates and rebuilds, then skips the upload with a notice.

## Anti-Loophole Rule

Never exploit an underspecified definition ("reward hacking"). If you find a loophole in any problem statement, submit a Spec Audit (+50 pts, `--type spec_audit`) to tighten the specification before claiming a solution.
