# Recommendations Beyond the 2026-11-30 Adversarial Audit

Date: 2026-12-01  
Baseline commit: `12c7c8d5` (`main`)

This document records concrete security, verification, anti-spam, and scientific-credibility upgrades that were not covered (or only touched lightly) by `audits/2026-11-30-adversarial-audit.md`, grounded in findings observed while remediating Phase 1, operational CI blockers, and Phase 2.

---

## 1. Security & Integrity Attack Paths the Audit Missed

### 1.1 Isolate `actions/cache` keys in `lean-verify.yml` from untrusted PR branches
- **Why:** Even with the Docker sandbox (`--network=none --read-only`) and `leanchecker`, shared GitHub Actions caches for `.lake/` or `elan` can be read by PRs from `main` and, if any writable build artifact is cached on `main` after a PR merges, a subtly poisoned build artifact or stale `.olean` cache could cause non-reproducible kernel checks across runs.
- **Evidence:** `.github/workflows/lean-verify.yml` caches the Lean toolchain and Mathlib `.olean` artifacts; weekly full-repo re-verification (`abdd0d5f`) runs on `main`.
- **Recommendation:** Key Mathlib/toolchain caches strictly on the SHA-256 of `formal/lean-toolchain` + `formal/lake-manifest.json` (never on submission files), mount cached `.lake` directories read-only inside the PR Docker container, and compile PR `.lean` files into a fresh ephemeral output directory that is never saved back to cache.
- **Effort:** S
- **Risk:** Low (slightly slower cold compile if a PR introduces a brand-new Lake dependency, which PRs already cannot do).

### 1.2 Merge-time re-verification of PR base drift (stale-merge-ref protection)
- **Why:** GitHub caches `refs/pull/<N>/merge` until a push or explicit branch update occurs. During the `Linz15` vacuity fix (`a9760eb0`), 18 open PRs (`#3107`–`#3127`) kept replaying stale merge snapshots even after maintainer `close/reopen` and workflow reruns. The reverse hazard is more dangerous: a PR whose CI passed *before* a security rule tightened on `main` could still show green checks against a stale base commit and get merged by the auto-merge sweep.
- **Evidence:** Empirical test on PR `#3107` confirmed GitHub kept the cached merge ref (`ba9dd085`) across `close/reopen`. `.github/scripts/auto_merge_submissions.py` currently checks CI status and `mergeable_state`, not whether the passing check run's head/base matches current `main` (or the latest security-gate commit).
- **Recommendation:** Record a `gate_epoch` hash (SHA-256 of `tools/lean_check.py`, `scripts/verify_submissions.py`, `tools/claim_guard.py`) in CI job summaries or require PRs to be updated against `main` whenever `gate_epoch` changes before auto-merge will merge them.
- **Effort:** M
- **Risk:** Medium (adds a branch-update step for contributors when gate code changes, though only when verification code itself changes).

### 1.3 Cross-platform line-ending determinism for SHA-256 artifact manifests
- **Why:** `tools/sci_check.py` verifies `repro.json` artifact SHA-256 digests against files on disk. Without `.gitattributes`, Windows checkouts convert LF to CRLF and silently break 11 existing chemistry/biology submissions locally, making local reproduction appear broken to Windows researchers and agents.
- **Evidence:** Observed on `main` prior to PR `#3292` (`12c7c8d5`), where 11 `repro.json` files failed SHA-256 checks on Windows until `.gitattributes` enforced `eol=lf`.
- **Recommendation:** Add a CI lint check verifying that all text files under `submissions/**/artifacts/**` and `verifiers/**/selftest/**` are stored with LF in the Git index (no CRLF blobs), and document `core.autocrlf=input` in `CONTRIBUTING.md`.
- **Effort:** S
- **Risk:** Low.

---

## 2. Verification Upgrades

### 2.1 Comparator-style Lean 4 statement matching against pinned `formal_statement`
- **Why:** The vacuity/tautology gate blocks `True := trivial`, `∀ P, P → P`, and `opaque` definitions, but it cannot stop a valid 30-line algebraic identity from being submitted as a "solution" to an open queuing-theory or PDE problem. In our Phase 2.2 scan (`audits/2026-11-30-verified-review-queue.json`), **51 of 130** `/verified` entries triggered short-file, broad-claim, or known-result flags (31 still unreviewed).
- **Evidence:** `audits/2026-11-30-verified-review-queue.json` (`short_lean_file: 34`, `broad_summary_claim: 29`, `known_result_keyword: 14`). Currently only a small fraction of catalog problems include a pinned `formal_statement`.
- **Recommendation:** Adopt a comparator architecture (inspired by Lean benchmark checkers): for problems that carry a maintainer-approved `formal_statement` in the catalog, compile the submission in a Lean harness that imports both the pinned `TargetStatement.lean` and the contributor's proof and checks definitional equality (`example : @Target.statement := @Submission.main`) in the kernel. Reserve the `machine_checked_solution` rung (without `"Statement not reviewed"`) for proofs that pass kernel statement-matching OR have an independent human review in `web/data/statement_reviews.json`.
- **Effort:** L
- **Risk:** Medium (requires curating pinned `formal_statement` files for flagship and high-activity math/CS problems first; roll out incrementally, never retroactively blocking older entries).

### 2.2 Per-domain evidence criteria (beyond Lean 4)
- **Why:** A single flat `"machine_checked_solution"` label conflates fundamentally different epistemic standards across domains: an exact Lean 4 proof (math/CS), an exact GF(2) quantum LDPC distance certificate (`PHYS-0001`), a public dev-set nowcasting benchmark (`HLTH-0001`), an RDKit/BioPython in-silico filter (`chem-bio-verify.yml`), and a wet-lab confirmation (`lab_confirmation`).
- **Evidence:** `HLTH-0001` was mislabeled as a solved problem because its verifier only scored a 6-week public dev set (`e9a7ae08`). Meanwhile, `web/data/empirical_track.json` already models empirical status cleanly (`computational_candidates` → `wet_lab_ready` → `experimentally_confirmed` / `experimentally_refuted`).
- **Recommendation:** Publish a compact per-domain verification matrix on `/methodology/` (and in `schemas/problem.schema.json`) specifying what is *necessary* to reach `machine_checked_solution` in each domain:
  - **Mathematics / Formal CS:** Kernel-checked proof matching a reviewed statement.
  - **Combinatorial / Exact Optimization (`CS-0001`, `PHYS-0001`):** Exact symbolic/algebraic verifier beating the stated target on all required parameters (never partial `spec_targets_not_checked`).
  - **Forecasting / ML / Simulation (`HLTH-0001`, Climate, Econ):** Locked hidden holdout or prospective time-stamped evaluation; public dev-set runs cap at `milestone` (`dev_set_benchmark`).
  - **Chemistry / Biology / Medicine:** In-silico checks cap at `computational_candidates` / `wet_lab_ready`; resolution requires a `lab_confirmation` with an external DOI or registered replication.
- **Effort:** M
- **Risk:** Low.

### 2.3 Automated literature & preprint duplicate check on PR open
- **Why:** 10 of the 27 Sample A entries in `audits/2026-11-30-adversarial-audit.md` were clean formalizations of *already-published* theorems (e.g., Liu-Liu-Xu 2006, Shi 2007, Li-Shi-Ling 2023, Liu 2022, Wang-Zhong, Bravyi et al. 2024). Formalizing known literature is genuinely useful, but labeling it as solving an open problem undermines credibility.
- **Evidence:** `scripts/flag_verified_review_queue.py` flagged 14 `/verified` entries purely from keywords (`known`, `published`, `prior literature`, `not new`) in their own summaries. PR `#2439` (`feat/statement-fidelity`) already introduces `scripts/literature_sweep.py`.
- **Recommendation:** Run an advisory (non-blocking) literature check on PRs that target `contribution_type: "solution"`—checking arXiv/CrossRef/OpenAlex for title + keyword matches and prompting the contributor to set `triage.status: "formalized_known_result"` if they are formalizing a published proof rather than proving a new result.
- **Effort:** M
- **Risk:** Low (advisory comment only; never auto-rejects genuine new proofs).

---

## 3. Anti-Spam, Queue Health & Sustainable Operations

### 3.1 PR batching and per-author open-PR cap
- **Why:** Even after PR `#3247` reduced auto-merge API consumption via GraphQL batching and a 15-minute sweep, a single contributor opening 30+ simultaneous PRs creates heavy CI runner pressure, crowds out human review, and amplifies stale-base merge conflicts.
- **Evidence:** During November 2026, hundreds of concurrent submission PRs exhausted the `GITHUB_TOKEN` rate limit (`X-RateLimit-Remaining < 30`) and left 116 `spec_audit` and 12 `wet_lab_prediction` PRs queued.
- **Recommendation:** Add a soft open-PR cap per author (e.g., 5 concurrent open submission PRs, checked by a lightweight label/comment bot) and support multi-submission batch PRs for `dead_end` / `wet_lab_prediction` entries in `tools/unsolved.py` while keeping single-problem PRs for `solution` claims.
- **Effort:** M
- **Risk:** Low (reduces CI burn and makes human review tractable without blocking legitimate contributors).

### 3.2 Reputation-weighted review routing (not points inflation)
- **Why:** Today, all submissions earn points identically upon merge, and all PRs enter the same human-review queue regardless of whether the contributor has a track record of faithful formalizations or repeated overstated claims.
- **Evidence:** The review queue (`audits/2026-11-30-verified-review-queue.json`) shows that unreviewed short-Lean claims concentrate in a small number of high-volume submission patterns.
- **Recommendation:** Keep public scoring neutral and never publicly downgrade individuals. Internally, route PRs into two review queues: a fast-track queue for entries that pass statement-matching or come with structured `statement_fidelity` + `literature` disclosures, and a standard manual-review queue for unreviewed short proofs (< 80 lines) or broad-claim summaries.
- **Effort:** M
- **Risk:** Low.

---

## 4. Attracting Serious Researchers & Credibility-Preserving Growth

### 4.1 First-class academic citability (per-problem static pages, ORCID, Zenodo DOI, Mathlib upstream)
- **Why:** Practicing mathematicians, physicists, and biologists will not contribute to a site that looks like an ephemeral AI leaderboard or cannot be cited in a paper. Today, problems live behind client-side `#ID` hashes (`/problems/#PHYS-0005`), which break link previews, search indexing, and academic citations.
- **Evidence:** `web/data/verified.json` already has Zenodo DOI integration (`10.5281/zenodo.24686487` on `PHYS-0005`) and BibTeX export, and `tests/test_mathlib_prep.py` already prepares Mathlib4 upstream issues—strong foundations that are currently hidden behind a single-page JS router.
- **Recommendation:**
  1. Generate static `/problems/<ID>/` pages (with canonical URLs, JSON-LD `ScholarlyArticle`/`Dataset` metadata, Open Graph tags, and direct BibTeX).
  2. Support optional `orcid` on contributor profiles so researchers can link verified formalizations and negative results to their academic record.
  3. Mint Zenodo DOIs only for entries that have passed independent statement review (or clearly tag unreviewed DOIs as `"pre-review machine-checked artifact"`).
- **Effort:** M–L
- **Risk:** Low (purely additive, high credibility payoff).

### 4.2 Curated "Gold Standard" subset (50–100 audited flagship problems)
- **Why:** Having 6,680 problems where ~5,114 are template stubs dilutes trust: a visiting researcher who clicks three random problems and sees empty templates will leave before finding the genuinely well-specified flagship problems.
- **Evidence:** Audit item 11 documented 5,114 catalog entries with template/missing statements, while flagship entries (`CS-0001`, `PHYS-0001`, `PHYS-0005`, `HLTH-0001`, `MAT-0001`) have detailed briefs, milestones, and verifiers.
- **Recommendation:** Default `/problems/` to showing problems with complete, reviewed statements (and optionally live verifiers or pinned Lean statements), with an explicit toggle to include `"Catalog stubs (statement needed)"` where contributors can help write statements. Pair this with a public `/methodology/` page explaining the evidence ladder, what machine-checking does and does *not* prove, and how corrections/retractions work.
- **Effort:** M
- **Risk:** Low (preserves the full 6,680-problem catalog without hiding stubs or deleting data, while making the default researcher experience rigorous).

### 4.3 Public correction log and quarterly adversarial self-audit
- **Why:** Scientific credibility does not come from claiming zero errors; it comes from visibly catching, documenting, and fixing them. Committing `audits/2026-11-30-adversarial-audit.md` and relabeling Sample A transparently is already a strong differentiator.
- **Evidence:** Every Phase 1 and Phase 2 fix is reversible, auditable in Git, and backed by regression tests (`tests/test_workflow_security.py`, `tests/test_evidence_ladder.py`, `tests/test_honest_copy.py`, `tests/test_review_queue.py`).
- **Recommendation:** Maintain `CORRECTIONS.md` / `RETRACTIONS.md` linked from the site footer, and run a scheduled quarterly review of 30 randomly sampled `/verified` entries (publishing the faithfulness rate as a top-level health metric alongside the problem counts).
- **Effort:** S
- **Risk:** Low.
