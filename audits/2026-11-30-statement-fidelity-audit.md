# Statement fidelity audit (2026-11-30)

Internal self-audit of Unsolved Science against four recurring concerns about AI-assisted, Lean-checked
open-problem projects. The goal is to find our own gaps and fix them. It is not a review of any other project.

The concerns:

1. **Independent statement review.** Is the formal Lean statement faithful to the real open problem, or a weakened or trivialized version?
2. **Literature checks.** Is the problem already solved? Are "new" results already known?
3. **Unresolved mathematical objects.** Does a statement depend on undefined or unformalized objects, placeholders, axioms passed off as definitions, or vacuous hypotheses?
4. **Scaffolding.** Lean can validate statements that don't mean anything. A raw proof artifact is of little use without a human-readable summary, a proof sketch and its dependency structure.

Scope:
- `main` at `28fe29d4`.
- `web/data/verified.json` regenerated locally with `scripts/build_community.py --verified-only`: 118 entries (110 Lean 4, 8 registered-verifier) across 101 problems.
- 24 Lean entries sampled by hand (listed below).
- Every one of the 110 Lean files scanned mechanically.

## Summary of verdicts

| # | Concern | Before this PR | After this PR |
|---|---|---|---|
| 1 | Independent statement review | **Partial** | **Partial (made visible)** |
| 2 | Literature / prior-art checks | **Missing** | **Partial** (sweep flags 326 catalog entries) |
| 3 | Unresolved objects / axioms / vacuity | **Partial (strong on axioms)** | **Partial+** |
| 4 | Scaffolding (summary, sketch, structure) | **Partial** | **Partial+** |

What existed before this PR for each concern:

1. **Statement review.** `spec_audit` submissions (2,549 merged) and catalog `spec_audit` status (46 `verified_spec`, 6,657 `community_audit_needed`) cover problem *specs*. Per-result statement review was only a printed "maintainer confirms" note, which doesn't block auto-merge.
2. **Literature.** References are listed (109/110 Lean entries) but there is no prior-art status. Catalog problems have no "known solved" check.
3. **Axioms and placeholders.** Strong: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` and `extern` are blocked, and an in-Lean axiom audit runs with a nonce. Gaps: no `opaque` ban and no vacuity lint. Custom `def`s are unreviewed.
4. **Scaffolding.** A plain-language `summary` is required, and 98/110 Lean entries ship a README/PDF write-up. There is no proof sketch field and no statement of scope.

What this PR changes for each concern:

1. **Statement review.** Every `/verified` entry now shows a statement-review label. All legacy entries honestly read "Statement not yet reviewed". Reviews by people other than the submitter go in `web/data/statement_reviews.json`.
2. **Literature.** New Lean results must declare `literature.status` plus search notes. `not_checked` is flagged for review.
3. **Axioms and vacuity.** `opaque` is rejected. `False` / `¬True` / `0 = 1` hypotheses and bare `True` conclusions are rejected. New results must name their custom definitions in `statement_fidelity.note`.
4. **Scaffolding.** New Lean results must give a `proof_sketch` and a `statement_fidelity.scope`. `/verified` shows both.

## 1. Independent statement review

### Evidence

- `tools/submission_lib.py::_check_lean_proof` appends the human-review note *"maintainer confirms the theorem statement faithfully formalizes {pid} (a clean proof of a weaker statement is not a solution)"*. `web/agent.txt` says the same.
- `.github/scripts/auto_merge_submissions.py` merges submission-only PRs once `validate-and-verify` and `lean-verify` are green. It doesn't read the human-review list. In practice, most Lean results on `/verified` reached `main` without a recorded statement review.
- `/verified` labeled every Lean entry "Lean 4 Verified". It didn't distinguish "the proof is correct" from "the statement is the open problem".
- The catalog `spec_audit` mechanism (loophole reports, `verified_spec` status) is real and well used. It reviews *problem specifications*, not *submitted formal statements*.
- Catalog records have no `formal_statement` field (null for all 6,703). For survey-paper problems (`ARX*`), the "statement" is the paper abstract. One paper often contains many questions, so "solution" has no precise target.

### Verdict: partial

The intent is documented, but nothing records or displays whether a statement review happened, and auto-merge can bypass it.

### Sample findings (24 Lean entries)

Each entry below was checked by comparing the main theorem(s) with the submission summary and the catalog problem. One source PDF was opened (Kátai–Phong 2015) to check a formal conjecture against the printed text.

**Faithful and honestly scoped (no action beyond review labeling)**

- `FORM-21566` (Kátai–Phong Conjectures 3 and 4).
  - `Conjecture3` / `Conjecture4` match the printed statements in Acta Cybernetica 44 (2015), p. 233, word for word (`a ≠ b`, completely additive `f1, f2`, congruence mod 1 on shifted primes).
  - The counterexample (`v_3/2`, shifts 3 and 9) is elementary. That suggests the printed conjecture may not be what the authors intended, which is worth stating on the entry.
  - Literature: the submission cites arXiv:2611.14580. Whether that is prior or concurrent work is not recorded.
- `FORM-21605` (De Koninck–Kátai–Phong Conjecture 3). The definitions of `HasStrongLimitModOne` and `SinglePhaseDecomposition` read as a faithful rendering. They should be compared line by line with the paper by a reviewer.
- `ARXM-30123` (Friedland haffnian minimum). It is an explicit finite counterexample. The summary credits the earlier disproof, which is a good literature practice to generalize.
- `ARXM-30019` (geodesics Question 9.2.1). It is a general statement over compact direction spaces with abstract trajectories. The modeling hypotheses (`hderiv`) are explicit.
- `MATH-10390` (two entries, Beal milestone M2). The statements are exactly `a^x + b^y ≠ c^z` under the stated divisibility conditions.
  - These are classical corollaries of FLT for exponents 3 and 4.
  - One summary says the result is derived from Mathlib's FLT results, so it is "known result, new formalization". That should be explicit (now `literature.status`).
- `MATH-10088` (Collatz milestone M2). There are no cycles with ≤ 200 odd steps. It cites Hercher, whose published bounds are much stronger, so it is a known result, new formalization.
- `CS-10005` (generic-group dlog lower bound). It follows the classic Shoup bound in a concrete model and cites Shoup. Known result, new formalization.
- `CS-10004` / `CS-10005` statement milestones (M1). They define the decision/search problems and check basic properties. They are honestly labeled as statement milestones.
- `ARXC-30003`. The summary itself says which parts are proved for all `k` and which only for `k = 1, 2`. This is the model to copy.
- `ARXM-30144` (`albertojrigail`, 2.8k lines). It is a substantive formalization of bounds, with Problems 2–5 marked open in the summary.

**Scope mismatch: Lean file checks supporting identities, main claim is informal**

This is the most important finding. For these entries, the Lean file proves short algebraic or ring identities, finite matrix computations, or inequalities over ℝ. The claimed answer to the open question lives in a README or an external repository and is not formalized.

The Lean proof is correct, but "Lean 4 Verified · Solution" overstates what the machine checked. The math may well be right. The problem is the label.

| Entry | What the Lean file proves | What the summary claims |
|---|---|---|
| `ARXC-30031` | a 4-line rational identity for splitting a priority class, plus `(a-b)(c-d)` expansion | optimal encoders and the exact `4^-k` penalty law for M/G/1 priority queues |
| `ARXC-30049` | moments of one 4×4 integer matrix by `decide`, plus two `ring` identities | disproof of Deniskin–Benzi Problem 1 and classification of collision sets |
| `ARXC-30086` | a ring commutator identity and one 3×3 bracket computation | necessary and sufficient Lie-rank condition for autoparallel leaves for every monotone metric |
| `ARXC-30053` | three real polynomial (in)equalities | exact minimax excess risk, phase transition, consistency criteria |
| `ARXP-30076` | three real identities and inequalities | refutation of Conjecture 3.22 and the exact uncertainty region |
| `ARXP-30016` | three real inequalities | Gaussian channel protection theorems and sharp fidelities |
| `ARXM-30069` | a residual identity and one rational identity | existence of a Jacobi recurrence with the stated spectral properties |
| `ARXM-30144` (second entry) | three real inequalities | optimal R⁴ star of degree N+3 and classification of minimizers |
| `ARXM-30029`, `ARXP-30008`, `ARXM-30167` | short algebraic identities / abstract lemmas | full answers to the respective questions |
| `PHYS-0005` | `R S/(S-R) ≤ I`, with the Cauchy–Schwarz step and `E = -(v²/12) I` passed in as hypotheses | sharp negative-energy bound for every smooth spherical Alcubierre wall. The file's own docstring is honest ("exact algebraic core"); the physics, the integral identity and the energy functional are not formalized. |
| `ARXM-30037` | a finite combinatorial certificate on lists | Minkowski indecomposability of every convex realization. The geometric step from certificate to theorem is informal. |
| `MATH-10002` (periodic shear) | regularity for finite-Fourier unidirectional shear flows | conditional regularity milestone. Unidirectional shear reduces Navier–Stokes to the heat equation, which is classical. The custom `PeriodicSolution` structure needs a reviewer to check that it matches the Clay formulation. No references are given. |

The mechanical scan supports this pattern. 32 of the 110 Lean entries are ≤ 70 lines. Most of them have no definitions tied to the problem's objects and close every goal with `ring`, `nlinarith`, `field_simp` or `decide`.

Short is not wrong: `ARXM-30123` is 99 lines and faithful. The label should say `supporting_lemmas` / `partial_progress` instead of an unqualified "solution". Because these are `solution` entries, they also count toward "solved" in `progress_summary`.

**Not found:**
- statements with `False` hypotheses or a bare `True` conclusion;
- `opaque` constants or custom `axiom`s (all 110 files pass the stricter static gate added in this PR);
- `def`s that obviously hard-code the conclusion.

Custom definitions (`Conjecture3`, `SinglePhaseDecomposition`, `PeriodicSolution`, `IsSqAreaTriangle`, …) are where a trivialization would hide. They still need human eyes.

## 2. Literature checks

### Evidence

- The schema had an optional `references` array and no field for "what did you search, and is this already known?".
- The catalog is imported from OpenAlex, arXiv and Wikipedia metadata. All 6,703 records are `status: open`. Nothing checks whether a problem has since been solved; survey papers from 2002–2019 (e.g. CCCG 2002, Kátai–Phong 2015) may contain questions answered later.
- In the sample, at least four entries are known results formalized anew (the Beal / FLT corollaries, Collatz short cycles, the Shoup generic-group bound, unidirectional shear flows). They are useful formalizations, but they are not new mathematics, and nothing in the data says so.

### Catalog-level finding: resolved problems listed as open

The new `scripts/literature_sweep.py` was run offline on 6,680 catalog entries. It flags **326 likely-resolved
candidates** for review:

- **high: 167**
  - 157 because the catalog entry's own source title announces a resolution ("A proof of the Kahn–Kalai conjecture", "A counterexample to the Hirsch Conjecture", "Solution to an open problem on …");
  - 19 that match the curated list of famous resolutions, including `MATH-10362` Riemann hypothesis (Alpöge, Lean, 2026-11-20).
- **medium: 126**, mostly merged spec audits that already say "already solved".
- **low: 33**.

Three root causes:

1. **OpenAlex import.** It took papers that *solve* a problem as if they *posed* it, because "open problem" or "conjecture" appears in the title.
2. **Wikipedia "recently solved" list.** Items from that list (`MATH-104xx`–`MATH-105xx`, e.g. "Kahn–Kalai conjecture (Jinyoung Park and Huy Tuan Pham, 2022).") were imported as open problems.
3. **No feedback from spec audits to status.** Contributors already reported many of these in spec audits, but nothing turned those reports into a status change.

The sweep changes no status. `MATH-10361` / `MATH-10362` are handled in PR #2404 (`web/data/external_results.json`, read-only here). The sweep will flag them as high once that file records the full-statement result.

### Verdict: missing (before), partial (after)

What is now in place:
- per-result `literature` metadata;
- a CI-tested offline sweep;
- a weekly online sweep (Wikipedia + OpenAlex) in `.github/workflows/literature-sweep.yml`.

Triage of the 326 candidates is still a human job.

## 3. Unresolved objects, placeholders, smuggled axioms, vacuity

### Evidence

- `tools/lean_check.py` already rejects:
  - `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `debug.skipKernelTC`, `#exit`, `prelude`, and non-whitelisted imports;
  - any declaration that depends on axioms other than `propext` / `Classical.choice` / `Quot.sound`. This runs inside Lean via `collectAxioms`, with a random nonce. Self-tests are in `formal/selftest/`.
- Gaps:
  - `opaque` was allowed. It adds no axiom, but a theorem about an opaque constant says nothing checkable.
  - Hypotheses such as `(h : False)` / `(h : 0 = 1)` and conclusions that are just `True` were allowed.
  - Custom `def`s that change the meaning of the problem cannot be caught mechanically.

### Verdict: partial (strong on axioms, now stronger on vacuity; definitions still need human review)

## 4. Scaffolding

### Evidence

- `summary` (20–2000 chars, plain language) is required. 98/110 Lean entries ship a README/PDF write-up as `artifact_file`, and `/verified` links the proof and submission. Some entries also carry Zenodo DOIs and BibTeX.
- There was no proof-sketch field, no "main theorem" pointer and no scope statement. A reader of a 3,000-line file has to guess which theorem is the result.

### Verdict: partial

## Changes in this PR

1. **Static gate** (`tools/lean_check.py`, run in `validate-and-verify` and `lean-verify`):
   - Rejects `opaque` declarations.
   - Rejects syntactically vacuous statements: binders of type `False`, `¬True`, `0 = 1`, `Fact False`, or a theorem whose statement is `True`.
   - Deliberately conservative: all 196 existing `.lean` files still pass.
   - New self-tests: `formal/selftest/should_fail/{Opaque,VacuousHypothesis,VacuousConclusion}.lean`.
2. **Submission metadata** (`schemas/submission.schema.json`, `tools/submission_lib.py`):
   - New fields:
     - `statement_fidelity` = `main_theorems` (checked to exist in the Lean file), `scope`, `note` and optional `source_statement_url`;
     - `literature` = `status`, `search_notes` and `prior_work`;
     - `proof_sketch`.
   - **Required** for Lean `solution` / `milestone` submissions dated **2026-12-07 or later**, which gives open PRs a week. Earlier submissions are grandfathered.
   - `literature.status = not_checked` is accepted but flagged for review.
3. **Tooling** (`tools/unsolved.py`): `submit-init --proof-file ….lean` writes a TODO template for the three fields (CI rejects unfilled TODOs). `submit --fidelity fidelity.json` merges them into a one-command submission.
4. **`/verified`** (`scripts/build_community.py`, `web/assets/app.js`, `web/assets/styles.css`):
   - Every entry gets `statement_review`:
     - `independent` — a row in `web/data/statement_reviews.json` by a reviewer who is not the submitter;
     - `disputed` — an independent verdict of `not_faithful` / `trivialized`;
     - `self_documented` — fidelity, literature and sketch were provided;
     - `unreviewed` — all legacy entries today.
   - The page shows the label, the scope, and expandable "Statement fidelity" / "Proof sketch" sections.
   - A one-line note on the page explains that machine-checked means the proof is correct, and that statement fidelity is a separate human check.
   - Counts include `statement_reviewed`.
5. **Already-solved check**:
   - `scripts/literature_sweep.py`: offline signals plus optional `--online` Wikipedia/OpenAlex checks, free APIs only.
   - `web/data/known_resolutions.json`: curated resolutions plus an `acknowledged` triage list.
   - `.github/workflows/literature-sweep.yml`: weekly run, read-only, results in the job summary and a JSON artifact.
   - `tests/test_literature_sweep.py`, run in `verify-pr.yml`.
6. **Docs**: `CONTRIBUTING.md` ("Statement fidelity and literature", independent review process) and `web/agent.txt`.
7. **Tests**: `tests/test_statement_fidelity.py` (14 tests, added to `verify-pr.yml`) and an extended `tests/test_lean_integration.py`.

## Recommended follow-ups (not in this PR)

- **Gate auto-merge on scope.** Teach `auto_merge_submissions.py` to hold Lean `solution` PRs whose `statement_fidelity.scope` is `supporting_lemmas`, `statement_only` or `partial_progress` for a human. Those should usually be milestones.
- **Count only reviewed results as solved.** Make `progress_summary` count a problem as **solved** only when its solution has an `independent` / `faithful` statement review. Report "machine-checked, statement unreviewed" separately.
- **Review queue.** Seed a review queue with the scope-mismatch entries listed above. Ask their authors to add `statement_fidelity` (scope `supporting_lemmas` where accurate) and invite independent reviewers. Keep the tone collaborative: the underlying math may be right.
- **Pin source statements.** Add a `formal_statement` / `source_statement_url` to catalog records, starting with the flagship and `MATH-*` problems, so that fidelity can be checked against a fixed target. Split multi-question survey problems into sub-questions.
- **Triage the 167 high-confidence sweep candidates.** Add a `resolved` catalog status with a `resolved_by` reference, so a solved entry leaves the open list without being deleted. Also fix the OpenAlex/Wikipedia importers so they skip resolution-titled papers and "recently solved" items.
- **Upstream statements.** For well-known conjectures, prefer statements already reviewed upstream (e.g. google-deepmind/formal-conjectures, Mathlib) and record the link.
