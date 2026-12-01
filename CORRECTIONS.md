# Public Correction Log

Unsolved Science does not delete historical records when an error is found. Instead,
entries are neutrally relabeled with a recorded reason and source, and every
material correction is logged here.

## 2026-12-01 — Phase 3: Catalog honesty triage
- **Template stubs (`statement_status: "missing"`):** Marked 5,114 of 6,680 catalog
  entries (imported from OpenAlex without self-contained problem statements) with
  `statement_status: "missing"` and excluded them from the ready-open count.
  Zero entries deleted.
- **Already-resolved entries (`status: "resolved_elsewhere"`):** Marked 134 catalog
  entries as `resolved_elsewhere` (46 entries `MATH-10488`–`MATH-10533` from
  Wikipedia's *"Problems solved since 1995"* list, plus 88 entries whose source
  paper titles announce a proof, disproof, counterexample, or resolution).
  New `solution`/`milestone` claims on these IDs are closed; historical records
  remain intact.
- **Importer fixes:** Fixed nested-heading skipping in Wikipedia importers and
  removed the misleading template sentence from OpenAlex imports.

## 2026-12-01 — Phase 2: Evidence ladder, Sample A triage, and site copy
- **Evidence ladder:** Introduced canonical evidence levels
  (`machine_checked_solution` › `machine_checked_partial` › `formalized_known_result`
  › `milestone` › `claimed_unverified` › `open`, plus `resolved_elsewhere`).
- **Sample A relabeling:** Added reversible, neutral `triage` metadata to 27
  audited `/verified` entries (10 `supporting_lemmas`, 7 `partial_progress`,
  10 `formalized_known_result`) per `audits/2026-11-30-adversarial-audit.md`.
  Published a flag-only human review queue (`audits/2026-11-30-verified-review-queue.json`)
  identifying 51 of 130 `/verified` entries for review.
- **Site copy:** Renamed `/verified` from *"Verified breakthroughs"* to
  *"Machine-checked results"*, labeled unreviewed solutions as *"Claim"* with a
  *"Statement not reviewed"* chip, and removed overstated universal claims.

## 2026-11-30 — Phase 1: Verification & security remediation
- **Lean 4 gate & Docker sandbox:** Banned metaprogramming/IO/unsafe constructs,
  added Docker `--network=none --read-only` isolation and `leanchecker` kernel
  re-verification, and added vacuity/tautology/opaque checks (with follow-up
  false-positive fix `a9760eb0` for `Linz15.lean`).
- **Solved count & attribution:** Restricted `progress.solved` to machine-checked
  solutions (moving unverified `.md`/`.py`/`.cpp` claims to `claimed_unverified`
  at 0 points) and enforced PR-author attribution matching.
- **HLTH-0001:** Relabeled the public 6-week dev-set submission to milestone
  `HLTH-0001.M1` (`triage.status: "dev_set_benchmark"`) and blocked `solution`
  claims whenever a verifier reports non-empty `spec_targets_not_checked`.
- **External resolutions:** Credited `MATH-10362` (RH) and `MATH-10361` (GRH
  Dirichlet) as external resolutions (`counts_for_leaderboard: false`).
