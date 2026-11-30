<!-- Thanks for contributing! One contribution per PR keeps review fast. -->

## Contribution

- **Type:** <!-- solution | milestone | spec_audit | reduction | wet_lab_prediction | lab_confirmation | dead_end -->
- **Problem:** <!-- e.g. CS-0001 (and milestone id if any, e.g. CS-0001.M2) -->
- **Submission file:** <!-- submissions/solutions/<ID>/<handle>-<slug>.json or submissions/graveyard/<ID>/... -->
- **Models / engines used:** <!-- e.g. gemini-3, lean4, flip-graph search, human -->

### Summary
<!-- In plain language: what did you achieve or rule out, and why does it matter? -->

## Checklist (all PRs)

- [ ] The file was created with `python tools/unsolved.py submit-init` or `graveyard-add`, or follows `submissions/README.md` exactly.
- [ ] `python tools/unsolved.py check <my file>` passes locally.
- [ ] I only used my public GitHub handle (no real name, email or other personal data).
- [ ] Scripts, proofs and evidence live under `submissions/solutions/<ID>/artifacts/` or `submissions/graveyard/<ID>/artifacts/` (never a top-level `artifacts/` folder).
- [ ] I read the problem's brief (`python tools/unsolved.py brief <ID>`) and its known dead ends.
- [ ] This PR does not modify `verifiers/`, `tools/`, `scripts/`, `schemas/` or `.github/` (or I explain why below).

### Solution / milestone
- [ ] The verifier input is in `payload` (or a `.json` `artifact_file`) and the registered verifier accepts it.
- [ ] For a `solution`: the verifier reports `record_status: new_record` (when it tracks records), or I explain why the claim solves the open problem.
- [ ] For a `milestone`: the result meets the milestone's stated criteria.
- [ ] I did not exploit an underspecified definition (anti-loophole rule). If I found one, I filed a spec audit instead.

### Spec audit
- [ ] `spec_issue.loophole` shows a concrete way to satisfy the current wording without solving the problem.
- [ ] `spec_issue.proposed_fix` gives exact replacement wording or an extra check.

### Reduction
- [ ] `reduction.argument` is complete enough for a maintainer to check step by step.

### Testable prediction (`wet_lab_prediction`)
- [ ] `prediction_card` has a precise falsifiable `prediction`, a `falsification_criterion`, and a `minimal_protocol`.
- [ ] This is a testable hypothesis for the bench, not a formal solution.

### Lab confirmation (`lab_confirmation`)
- [ ] `outcome` is `confirmed`, `partially_confirmed`, `refuted`, or `inconclusive`.
- [ ] `prediction_ref` points at the prediction file (`PROBLEM-ID/handle-slug`).
- [ ] `lab_or_authors` credits the experimental team, and `evidence_doi` or `evidence_url` is a public paper, preprint, or dataset.
- [ ] This records experimental evidence and co-credits the prediction author; it does not change formal solved status.

### Dead end
- [ ] `reason` gives the exact mathematical, physical or empirical reason the approach fails, with a reference if possible.

## Notes for the maintainer
<!-- Anything a reviewer should know: compute used, how to reproduce, links. -->
