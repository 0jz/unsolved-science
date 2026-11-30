# Adversarial audit — Unsolved Science (unsolvedscience.org)

**Audit date:** 2026-11-30  
**Repo:** https://github.com/Okidoki9903/unsolved-science (commit `82dd7ac`)  
**Live site:** https://unsolvedscience.org  
**Auditor stance:** independent, adversarial, evidence-first. No production exploitation; all reproductions were local.

---

## Scope and method

- Cloned the public repo at `82dd7ac` (6,358 files, ~70 MB).
- Fetched the live site and `/data/*.json` on 2026-11-30.
- Inspected pages in Chromium at 1440×900, 1000×700 and 390×844 (CDP mobile emulation; `innerWidth=390`, `scrollWidth=390`).
- Analysed the catalog shards, submissions, verifier outputs and leaderboard with Python.
- Ran local reproductions in a scratch clone: schema validation, `verify_submissions.py`, `classify_verified`, `build_community.progress_summary`, `lean_check.py --static-only`, and the HLTH-0001 verifier.
- Did **not** write to production, open a PR, push a branch, or attack the live service.
- Counts are point-in-time; the site redeploys every 15 minutes.

I have not flattered the project. Where the project has already found its own defects (#2439), I say so and focus on whether the fixes are enforced.

---

## Executive summary — the 10 most dangerous credibility risks

1. **The catalog is largely not a catalog of open problems.** 5,114 of 6,680 entries (76.6%) carry the same template sentence — "Peer-reviewed open frontier (YEAR, N citations) in … Ready for anti-loophole formalization…" — instead of a problem statement. 147 titles begin with "A proof of…", "Solution to…", "Disproof of…" and similar; 46 records (MATH-10488–10533) are the Wikipedia "recently solved" list. A first-time visitor can click "A proof of Onsager's conjecture" and see it marked **open**.
2. **"Solved (verified)" includes claims no verifier checked.** Live progress says 135 solved; 41 of the 136 distinct solution-claimed problems have **no** `/verified` entry at all. Their `proof_file` values are `.md` (19), `.py` (18), `.cpp` (1), or absent (3). They still earn 500 points and count as solved.
3. **"Lean 4 Verified · Solution" overstates what was checked.** At least 13 `/verified` entries are 23–67-line supporting identities — e.g. ARXC-30031's entire Lean file is 26 lines proving `split_gain` and a `(a-b)(c-d)` expansion, while the page's summary claims an M/G/1 priority-queue law. Nine sampled entries are formalizations of published results. The badge is true about compilation, false about "solution".
4. **A one-line trivial Lean proof plus a grand summary reaches `/verified`.** Locally, `theorem audit_trivial : True := trivial` passed the static gate, `verify_submissions.py` passed, `classify_verified` returned `lean4`, the entry earned 500 points and `progress.solved` became 1. The only guard is a printed "maintainer confirms…" note that auto-merge never reads.
5. **HLTH-0001's "verified" solution is a public-dev-set fit.** The verifier says passing is "not proof of a breakthrough" and "Hidden holdout pending" (`verifiers/hlth-0001-nowcasting/verify.py:106`). A payload hand-fitted to the six public weeks passed `verified: true` with mean WIS 3.0 in my local run. The live `/verified` already lists a HLTH-0001 "Solution" with no `record_status`.
6. **Auto-merge pays for unreviewed spec audits and dead ends.** 2,556 spec audits and 95 dead ends were merged by path-only auto-merge, each worth 50/20 points. The #3 leaderboard entry has **29,260 points and 0 solved**. `CONTRIBUTING.md:148` says a maintainer reviews these; the code does not.
7. **Attribution is self-asserted, not "GitHub-verified".** `github_handle` is validated only as a regex; it is never compared with `pr.user.login`. Anyone can submit under `TerenceTao` or `LeventAlpoge`, auto-merge, and receive that person's avatar and profile link.
8. **Lean CI executes untrusted elaboration-time code.** The static gate forbids `sorry`, `axiom`, `native_decide`, etc., but not `run_cmd`, `#eval`, `initialize`, `macro` or `elab`. I passed a file containing `run_cmd` shell execution through `lean_check.py --static-only`; CI then compiles it. Artifact-only PRs are auto-mergeable. There is no sandbox, network isolation, or inert-export recheck.
9. **There is no independent statement review or literature record.** The only check is a human-review note; no field records who checked that the theorem is the catalog problem, and no field records prior art. #2439 is open, self-declared, has an empty `statement_reviews.json`, no ORCID/COI process, and no retraction policy.
10. **Governance and legal trust signals are missing.** No `LICENSE`, no `SECURITY.md`, no corrections/retractions page, no changelog, no contact, no dataset DOI; certificates are unsigned (`signed: false`). The committed `verified.json` has 33 entries while the live site has 118; committed `leaderboard.json` has 2 contributors and 0 solved while the live table has 10+ and 135. The external RH/GRH "solved" annotation (#2404, still open) is owner-approved with no second reviewer and no human-readable proof.

---

## Evidence base — the two required samples

### A. 30 `/verified` entries, checked against the catalog and the Lean file

"Faithful\*" means the summary and main theorem are consistent and the file is substantial; I did **not** line-by-line prove statement equivalence or recompile. "Known" means the entry itself admits a published/prior result.

| Entry | What the Lean/verifier actually shows | Catalog fit | Verdict |
|---|---|---|---|
| ARXC-30031 | 26 lines; `split_gain`, `covariance_pair` are `ring` identities | Catalog is a 362-char abstract; summary claims M/G/1 priority law | **Overstated** |
| ARXC-30049 | 24 lines; `moments` by `decide`, `heat_difference`, `equality_at_one` | Abstract; summary claims disproof + classification | **Overstated** |
| ARXC-30086 | 23 lines; `action_bracket`, one 3×3 bracket | Abstract; claims Lie-rank condition for every monotone metric | **Overstated** |
| ARXC-30053 | 30 lines; `centered_risk`, `equalizer_strict`, `best_prior_bound` | Abstract; claims minimax learner and phase transition | **Overstated** |
| ARXP-30076 | 24 lines; `strict_drop`, `centered_determinant` | Abstract; claims refutation of Conjecture 3.22 | **Overstated** |
| ARXP-30016 | 37 lines; real inequalities incl. `unrestricted_high_transmission` | Abstract; claims Gaussian-channel protection theorems | **Overstated** |
| ARXM-30069 | 29 lines; `residual`, `error_ratio` | Abstract; claims Jacobi recurrence with spectral properties | **Overstated** |
| ARXM-30029 | 30 lines; `boundary_sums`, `unique_sums` | Abstract; claims inverse Laplace transforms/uniqueness | **Overstated** |
| ARXP-30008 | 67 lines; norm/algebra lemmas; summary itself says spectral argument "requires mathematical review" | Abstract | **Overstated** |
| ARXM-30167 | 38 lines; `moment_vanishing`, `excludes_closed_orbit` | Abstract; claims answer to Question 3 | **Overstated** |
| PHYS-0005 | 64 lines; `reciprocal_weight_cancellation`, `radial_total_energy_strict_bound` | Catalog asks bounds for subluminal/superluminal warp metrics and QEIs; Lean covers the spherical constant-speed wall | **Partial** |
| ARXM-30037 | 56 lines; `finiteCertificate` list checks | Geometric step from certificate to theorem is informal | **Partial** |
| MATH-10002 | 262/276-line milestones; `shear_convection` | Catalog statement is only "Navier–Stokes existence and smoothness"; Lean covers unidirectional shear | **Partial** |
| ARXC-30004 | 150 lines; summary: "Formalizes the known affirmative answer … previously established" | Known result | **Known/overstated** |
| FORM-20302 | 275 lines; "formalization of the published answer" | Catalog statement is boilerplate; problem is a 2006 paper title | **Known + non-problem** |
| FORM-20663 | 385 lines; "formalization of the published answer by Huan-Nan Shi" | Known result | **Known** |
| ARXC-30140 | 515 lines; formalizes Li–Shi–Ling Thms 3.4/3.6/4.6 | Known result | **Known** |
| CS-0001 | 82-line milestone (Strassen/Winograd) | `record: matches_best_known`; summary says "It is not new" | **Known milestone** |
| PHYS-0001 | 63/192-line milestones (BB72) | Summary says "The code is not new" (Bravyi et al.) | **Known milestone** |
| HLTH-0001 | 672-line Python; public 6-week dev set; verifier says "not proof of a breakthrough" | Catalog asks a strictly causal nowcaster under reporting delays | **Overstated** |
| ARXC-30003 | 412 lines; summary says full statement only for k=1,2; arbitrary k not formalized | Abstract | **Partial** |
| ARXM-30028 | 242 lines; summary says 2008 Theorem 1.15 already implies forward reconstruction | Abstract | **Partial/known** |
| ARXM-30144 | 2,788 lines; Problem 1 only; Problems 2–5 open | Abstract | **Partial** |
| ARXM-30188 | 273 lines; summary says inequality and sharpness are "prior literature" | Abstract | **Known** |
| ARXM-30088 | 3,355 lines; formalization of Hechao Liu's published solution | Known result | **Known** |
| ARXM-30046 | 1,834 lines; explicit Wang–Zhong counterexample | Published counterexample, formalized | **Known** |
| ARXM-30098 | 4,652 lines; Euler Sombor extrema | Precise; substantial | **Faithful\*** |
| ARXM-30057 | 1,540 lines; Moshchevitin §2.2 | Precise; substantial | **Faithful\*** |
| ARXC-30055 | 568 lines; signed spectral-radius refutation | Precise; substantial | **Faithful\*** |
| ARXC-30100 | 2,998 lines; Problem 18(1) undecidability, independent Python checks | Precise; substantial | **Faithful\*** |

Rough verdict split: **11 overstated, 6 partial, 9 known/published, 4 faithful\***. The project's own #2439 audit reaches the same conclusion for "about 25" entries; it labels them "supporting_lemmas" but has not changed their public label.

### B. 50 catalog entries, across all six domains

I sampled 50 IDs: 10 OpenAlex "frontier" entries, 10 from the MATH-10488–10533 recently-solved block, 10 classic open MATH entries, 10 curated/flagship entries, and 10 "proof/solution" paper titles. Results:

- **20 were not open problems**: e.g. `MATH-10488` "Disproof of the Jacobian conjecture…", `MATH-10492` "Disproof of the Connes embedding problem", `MATH-10500` "Bunkbed conjecture (Gladkov, Pak, Zimin, 2025)", `MATH-10520` "Kahn–Kalai conjecture (Park–Pham, 2022)"; `FORM-21984` "A proof of Onsager's conjecture", `FORM-21985` "A Proof of CSP Dichotomy Conjecture", `FORM-21995` "A counterexample to the Hirsch Conjecture", `FORM-22091` "A proof of the Kahn–Kalai conjecture".
- **22 had only the template sentence**: e.g. `FORM-21566`, `HUM-20016`, `HUM-20026`, `PHYS-21476`, `SOC-20210`, `HLTH-20166`, `LIFE-20225`, `FORM-22082`, `PHYS-21379`, `SOC-20055`.
- **8 were well-posed-ish open problems**: `MATH-10415` Goldbach, `MATH-10417` twin primes, `MATH-10404` Brocard, `MATH-10405` Bunyakovsky, `MATH-10416` Legendre, `MATH-10418` n²+1, `MATH-10422` Schinzel H, `MATH-10474` Baum–Connes — though several statements are truncated and lack definitions.
- **Categories overlap**, so these do not sum to 50. Duplicates found: `MATH-10201`/`MATH-10526` ("Babai's problem"), `FORM-21565`/`FORM-21581`, `HLTH-20101`/`HLTH-20116`, `LIFE-20225`/`LIFE-20227`. Misclassification examples: `HUM-20016` (organismal biology filed under History of Science), `FORM-20302` (fuzzy filters filed under Algorithms), `ARXC-30031` (queueing filed under Databases & IR), `ARXC-30049` (subgraph centrality filed under Computer Vision), `ARXM-30024` (PDE filed under Optimization).

The project's own spec-audit corpus confirms the pattern: **143** audit summaries mention misclassification, **278** mention truncation, **710** mention a missing verifier or `verifiers/pending`, **100** contain "already solved/resolved", and **52** say the entry is "not an open problem".

---

## Findings table

Severity: **Critical** = materially misleads about a scientific result or grants unearned verified status; **High** = significant trust, security or legal exposure; **Medium** = UX/performance/accessibility; **Low** = minor.

| ID | Area | Severity | Evidence (file:line, entry, URL) | Why it matters | Concrete fix | Effort |
|---|---|---|---|---|---|---|
| A-01 | Catalog integrity | **Critical** | 5,114/6,680 entries are the template; e.g. `FORM-21566` statement in `web/data/shards/formal-sciences.json`; all `source_type: openalex_literature` | 76.6% of the catalog states no problem. "6,680 open problems" is a count of paper records, not problems | Add `statement_status: missing/abstract/formal`; exclude `missing` from "open"; replace with extracted problem statements or drop; publish the count | L |
| A-02 | Catalog integrity | **Critical** | 147 titles announce a proof/solution (e.g. `FORM-21984`, `FORM-21985`, `FORM-21995`, `FORM-22091`, `MATH-10488`, `MATH-10492`, `MATH-10500`, `MATH-10520`, `MATH-10533`); all `status: open` | Obvious solved problems are presented as open; a mathematician's first click destroys trust | Triage the 147 titles; add `resolved_elsewhere` with source and date; remove from open list and "solved" denominator | L |
| A-03 | Catalog integrity | **High** | 46 records `MATH-10488`–`MATH-10533` from Wikipedia's recently-solved list; 33 titles carry a 2015–2026 year | A whole block of the catalog is a "solved" list, not an unsolved list | Fix the Wikipedia importer to skip the recently-solved section; add a `solved_on_wikipedia` status; re-import | M |
| A-04 | Catalog integrity | **High** | 143 spec audits mention misclassification; `HUM-20016`, `FORM-20302`, `ARXC-30031`, `ARXC-30049`, `ARXM-30024`; 0 records have `authors`/`proposed_by` | Wrong subfield/domain and no proposer attribution make the catalog unusable for experts and unfair to sources | Add `proposed_by`, `source_authors`, `source_license`; reclassify via OpenAlex topic + human review; make subfield editable | M |
| A-05 | Catalog integrity | **Medium** | Near-duplicates `MATH-10201`/`MATH-10526`, `FORM-21565`/`FORM-21581`, `HLTH-20101`/`HLTH-20116`; 405 statements equal the title; 350 under 80 chars | Duplicates and title-only statements inflate counts and split discussion | Deduplicate by DOI/title/embedding; require a statement distinct from the title; add "needs definition" flag | M |
| B-01 | Verified/solved | **Critical** | `scripts/build_community.py:643` counts every `solution`; 41 of 136 solution problems absent from live `/data/verified.json`; 19 `.md`, 18 `.py`, 1 `.cpp`, 3 none | "Solved (verified) 135" is false for at least 41 problems; users see a solved count with no proof link | Count only independently reviewed `solution` or `record_status=new_record`; show "claimed, unverified" separately; do not pay 500 | M |
| B-02 | Verified/solved | **Critical** | `scripts/build_community.py:198` only checks `proof_file` ends `.lean`; 13 named entries 23–67 lines; `web/assets/app.js:1503` badge | "Lean 4 Verified · Solution" conflates "file compiles" with "solves the problem" | Rename badge to "Proof checked"; add `claim_scope: supporting_lemmas/partial/full`; block "Solution" without statement review | S/M |
| B-03 | Verified/solved | **High** | 10 explicit known-result summaries: `ARXC-30004`, `ARXM-30088`, `ARXM-30188`, `ARXM-30028`, `ARXM-30046`, `FORM-20302`, `FORM-20663`, `CS-0001`, `PHYS-0001`, `MATH-10390`, `CS-10005` | Re-formalizations of known results are counted as new solutions and influence the model benchmark | Add `novelty: new/formalization/known`; require `literature` metadata; show "known result, new formalization" badge; exclude from "new" counts | M |
| B-04 | Verified/solved | **High** | `ARXC-30003` summary: "Synchronization and the lower bound/uniqueness for arbitrary k are not formalized"; `ARXM-30144` Problem 1 only; `ARXM-30028` forward direction only | Partial results are presented as complete answers | Require `scope` with `proved`/`not_proved`; classify as milestone unless full statement | S |
| B-05 | Verified/solved | **Critical** | `tools/submission_lib.py:528` only appends "maintainer confirms…"; auto-merge never reads `human_review` (`auto_merge_submissions.py:777`) | No independent check that the Lean theorem is the catalog problem; the exact documented failure mode is live | Make statement review a blocking gate; record reviewer, date, theorem name, source statement; no auto-merge for unreviewed solutions | M |
| B-06 | Verified/solved | **High** | Schema has optional `references`; no `literature`/`prior_work`; 28 `/verified` summaries mention formalization/known/partial | The site cannot answer "was this already known?"; duplicate effort and false novelty | Add `literature.status` + `search_notes` + `prior_work`; require for new Lean; show on entry; run weekly sweep | M |
| C-01 | Pipeline/security | **Critical** | Local reproduction: `theorem audit_trivial : True := trivial` + summary "Complete proof of the Riemann hypothesis" → `lean_check --static-only` PASS, `verify_submissions` PASS, `classify_verified=lean4`, `points=500`, `progress.solved=1` | Anyone can get an unearned `/verified` badge and leaderboard points with a one-line file | Require theorem-name/statement match, statement review, and a registered verifier or two human reviewers before `/verified`; never auto-merge a `solution` without one | M |
| C-02 | Pipeline/security | **High** | `verifiers/hlth-0001-nowcasting/verify.py:34-42` public `GROUND_TRUTH`; `:106` "not proof of a breakthrough"; local hand-fitted payload → `verified: true`, WIS 3.0 | A public six-week dev set can be memorised; the site still calls it a Solution | Hidden holdout; or demote to "dev-set baseline" and do not count solved; require external validation | M |
| C-03 | Pipeline/security | **High** | `verifiers/phys-0001-qldpc/verify.py:13-14` "does not certify … family scaling"; `:248` `spec_targets_not_checked`; `submission_lib.py:671` only checks `record_status` | A single known code can be submitted as a "solution" to a family/threshold problem; the verifier's caveat is ignored | Add `claim_type` to verifier reports; fail solution claims when `spec_targets_not_checked` is non-empty; only milestones for single codes | S |
| C-04 | Process | **High** | 2,556 spec audits, 95 dead ends; `POINTS` `tools/submission_lib.py:32`; live leaderboard #3 `davegoldblatt` 29,260 pts/0 solved; `CONTRIBUTING.md:148` vs `auto_merge` path-only | Leaderboard measures volume, not verified progress; "Zero inflation" is false | Stop auto-merge for spec audits/dead ends; score only independently verified results; cap/day; separate contribution tabs | M |
| C-05 | Process | **High** | `auto_merge_submissions.py` uses `pr.user` only for the thank-you (`:403-405`); no `pr.user.login == github_handle` check; `submission_lib.py` validates only `^[A-Za-z0-9-]+$` | Anyone can claim a famous handle; "GitHub-verified attribution" is false | Compare PR author to handle, or require a signed commit/ORCID; show "identity verified" badge; allow team credit splits | S |
| C-06 | Process | **Medium/High** | 3 solutions on `ARXC-30100` with no `replication_of`/`supersedes`; 2 on `ARXC-30050`; 2 on `ARXM-30121`; claim guard is per-PR CI only (`claim_guard.py`) | Concurrent PRs all pass CI against the same old `main` and merge; first-verified-wins is not atomic | Re-run claim guard at merge time under a lock; reject if a holder exists; record merge order | S |
| C-07 | CI security | **High** | `tools/lean_check.py:49-63` forbids sorry/axiom/native_decide but not `run_cmd`/`#eval`/`initialize`; local `run_cmd` shell file PASS; `lean-verify.yml:81` compiles PR files | Untrusted PR code executes at elaboration time on the CI runner; cache poisoning and token exfiltration are possible | Ban `run_cmd`, `#eval`, `initialize`, `macro`, `elab` in the static gate; compile in a network-isolated, read-only container; separate "inert export" check | M |
| C-08 | CI security | **High** | `lean_check.py:184` runs `lake env lean` and appends the audit to the same file; no `lean4checker`/`nanoda`/comparator. Contrast Lean FRO: "checks ran on an inert export … out of reach of hypothetical malicious code" | The kernel check trusts the elaborator/environment; a malicious elaboration could in principle game the audit; no independent statement match | Export the proof and recheck with `lean4checker`/`nanoda`; add comparator-style statement matching against a pinned `formal_statement` | M |
| C-09 | CI security | **Medium** | `FORBIDDEN` lacks `opaque` and vacuity patterns; #2439 adds both but is open. CVE-2026-72711 (opaque/fvar) was fixed before 4.36.0 | Not a proven soundness hole on 4.36.0, but `opaque`/`True`/`False`-hypothesis proofs can look verified while saying nothing | Merge #2439's `opaque`/vacuity gate now; add "statement is not `True`/`False →`" lint; require theorem names | S |
| C-10 | Supply chain | **Medium** | `actions/checkout@v4`, `setup-python@v5`, `cache@v4`, `upload-artifact@v4`, `cloudflare/wrangler-action@v3`; `lean-verify.yml:44` elan from `master`; `deploy.yml:37` `cryptography>=42` | Tag-pinned actions and an unpinned installer can be compromised; the deploy job holds Cloudflare and signing secrets | Pin every action to a commit SHA; pin `cryptography==…` with hashes; download elan from a pinned release with a checksum | S |
| D-01 | Governance/legal | **High** | No `LICENSE`; GitHub API `"license": null`; only `README.md` + `CONTRIBUTING.md`; catalog statements are copied/truncated arXiv/Wikipedia text | Reuse is legally unclear; Wikipedia text is CC BY-SA and arXiv abstracts are not uniformly CC BY; a public "open" catalog without a license is not open | Add `LICENSE` (code) + `LICENSE-DATA` (CC BY 4.0/CC BY-SA as appropriate) + per-source `license`/`authors`; legal review of copied text | M |
| D-02 | Governance/legal | **High** | No `SECURITY.md`, `CHANGELOG`, `CORRECTIONS`, `RETRACTIONS`, `PRIVACY`, `CONTACT`; no retraction field in `schemas/problem.schema.json`; certificates `signed: false` in live `leaderboard.json` | No way to correct a wrong "verified" entry; no security disclosure; no accountability; unsigned hashes are not tamper-evident | Add all six; define `status: retracted` with reason/date/evidence; keep the entry visible with a red banner; rotate/sign certificates | M |
| D-03 | Transparency | **Medium** | Committed `web/data/verified.json`: 33 entries; live `/data/verified.json`: 118. Committed `leaderboard.json`: 2 contributors/0 solved; live: 10+/135 | A researcher who clones the repo gets different numbers from the site; reproducibility claim is weakened | Commit generated data or publish versioned release artifacts; add CI check that committed counts match a build; add `updated_at`/commit SHA | S |
| D-04 | External claims | **High** (conditional) | PR #2404 open (`merged: false`, 0 comments/reviews): sets `MATH-10361`/`MATH-10362` `status: solved`, `resolution.type: external`; `external_results.json` says "human understanding … still pending (Lean FRO: the community still has to explain them)" | A 17M-line Lean proof with no human-readable proof/peer review is labeled "solved"; owner-only approval; the parenthetical is a paraphrase, not a verbatim Lean FRO quote | Use `formally_verified_external_pending_review`; require an independent statement reviewer and a human-readable proof; add a retraction path; do not merge #2404 as-is | M |
| D-05 | Transparency | **Medium** | Only `web/data/dois.json` (PHYS-0005, `10.5281/zenodo.24686487`); no dataset DOI/version; `README` claims "cryptographic certificates" but live certs are unsigned | A DOI on one 64-line algebraic core can overawe; the catalog itself is not citable as a versioned dataset | Mint a Zenodo dataset DOI per release (shards + submissions + commit); sign certificates or label them "content hash, not signed"; show "self-archived technical note, not peer reviewed" | M |
| E-01 | Performance | **High/Medium** | `/problems/`: 25 requests, 884 KB transfer, **9.97 MB decoded**; `formal-sciences.json` 3.6 MB, 9.1 s in my run; all six shards loaded for client-side search | Mobile users download ~10 MB to search; LCP/INP suffer; "Core Web Vitals" likely fail on 3G | Prebuilt search index (Pagefind/lunr) + 50-result pages; split shards by subfield; server-side filters; lazy-load only the first page | M |
| E-02 | SEO/IA | **High/Medium** | `https://unsolvedscience.org/sitemap.xml` → 404; `https://unsolvedscience.org/problems/MATH-10513/` → 404; problem links are `/problems/#ID`; `robots.txt` is Cloudflare's content-signals template, no sitemap | Individual problems cannot be indexed, cited cleanly, or previewed; 6,680 pages are invisible to search | Generate static `/problems/<id>/` pages with canonical URLs, JSON-LD, per-problem OG; add `sitemap.xml`; keep hash links as redirects | M |
| E-03 | Mobile UX | **Medium** | 390×844: catalog's first screen is 18 filter chips; search appears below the fold; problems page copy says "each one ships with a verifier" | A newcomer's first action (search) is buried; the false verifier claim is the first thing read | Search first, sticky "Filters (n)" bottom sheet, collapse domains into a select; fix copy | S |
| E-04 | Accessibility | **Medium** | `web/problems/index.html:53` `<input type="search" id="search">` has no `<label>`/`aria-label`; `--text-tertiary #71717a` on black = **4.35:1** (`styles.css:879`), below 4.5:1 for small text; `esc()` does not escape `'` (`app.js:347-349`) | Screen-reader users cannot identify the search field; small labels fail WCAG AA; quote bug breaks interactive controls | Add a visually hidden `<label for="search">`; darken tertiary text to ≥4.5:1; escape `'`; replace inline `onclick` with `addEventListener` | S |
| E-05 | UI bug | **Medium** | `MATH-10513` card's Share button renders as `shareProblem(this, "MATH-10513", "Keller` — the apostrophe closes the single-quoted `onclick` (`app.js:1913`); 375 titles contain `'` | Share is broken on 5.6% of the catalog; a title containing `' onmouseover='…` is a stored-XSS vector if a title is ever user-supplied | Use `data-id` + event listeners, or `JSON.stringify` in a double-quoted attribute with `&quot;`; add a CSP | S |
| E-06 | Security headers | **Medium** | `web/_headers` has no CSP/X-Frame-Options/Permissions-Policy/HSTS; live HEAD has `x-content-type-options: nosniff` and `referrer-policy`, but no CSP | No mitigation for XSS; site can be framed; 6,680 user-controlled summaries render in the same origin | Add `Content-Security-Policy` (`default-src 'self'`; no inline script), `frame-ancestors 'none'`, HSTS, Permissions-Policy; move inline handlers to JS | M |
| E-07 | Copy/trust | **High** | `web/assets/app.js:1489`: "each one ships with a verifier"; 6,671/6,680 `verifier_repo` are `verifiers/pending/<id>`; only CS-0001/PHYS-0001/HLTH-0001 live; meta `web/index.html:8` says "anti-loophole audited"; 6,657 `community_audit_needed` | The first sentence a visitor reads is materially false; "verified every claim objectively" is an overclaim | Replace with "3 live verifiers; 6,677 awaiting one"; show "no verifier" badges; change "anti-loophole audited" to "audit coverage 23/6,680"; add a coverage meter | S |

---

## Attack paths (verified locally; no production exploitation)

### AP-1 — `/verified` without a real proof (critical)

1. Fork and add `submissions/solutions/MATH-10362/<handle>-rh.json` with `contribution_type: "solution"`, a grand `summary`, and `proof_file: "artifacts/Trivial.lean"`.
2. Add `artifacts/Trivial.lean`:

```lean
theorem audit_trivial : True := trivial
```

3. CI: `validate-and-verify` passes (schema + catalog; no verifier for MATH-10362); `lean-verify` compiles (0 `sorry`, standard axioms); `chem-bio` skipped.
4. `auto_merge_submissions.py` sees only added paths under `submissions/solutions/<ID>/` (`:133`), green checks (`:272`), and merges (`:777`). It never reads `human_review`.
5. `build_community.classify_verified` (`:198`) sees a `.lean` `proof_file` and returns `lean4`; `/verified` lists "Lean 4 Verified · Solution"; `points_for` gives 500; `progress_summary` counts the problem as solved (`:643`).

My local run: `lean_check --static-only` **PASS**, `verify_submissions` **PASS** (with two "needs human review" notes), `classify_verified=lean4`, `points=500`, `progress.solved=1`. I deleted the probe and did not push. The only thing I did not do locally is compile the Lean file (no toolchain installed); `theorem … : True := trivial` is core Lean and is exactly the kind of file the CI gate accepts.

**Fix:** statement-review gate, theorem-name/statement matching, and a rule that a `solution` without a registered verifier or two independent reviewers is never auto-merged and never `/verified`.

### AP-2 — Leaderboard without any scientific claim (high)

- Submit one `spec_audit` per catalog problem. 6,680 × 50 = **334,000 points**; all auto-merge if schema-valid and paths are correct.
- Current evidence: 2,556 spec audits already merged; #3 `davegoldblatt` has 29,260 points with **0 solved, 0 milestones, 0 dead ends**; `phase-shift-lab` has 11,940 with 0 solved. "Spec audits, reductions … credited after maintainer review" (`build_community.py:728`) is false; the merge is path-only.

**Fix:** stop auto-merging non-machine-checked types; score only verified results; cap per author/day; separate "audit" and "solver" leaderboards.

### AP-3 — Attribution theft (high)

- Put `"github_handle": "TerenceTao"` (or any public figure) in a valid submission. `submission_lib` only checks the regex; `auto_merge` never compares to `pr.user.login`; the leaderboard builds `avatar_url` and `handle_url` from the claimed handle (`build_community.contributor_entries`).
- The certificate is signed by the platform (or unsigned), not by the user; there is no identity proof.

**Fix:** require `pr.user.login == github_handle`, or a signed commit by that account; show "identity verified" vs "self-asserted".

### AP-4 — HLTH-0001 dev-set fit (high)

- Read the six public weeks in `verifiers/hlth-0001-nowcasting/verify.py:34-40`.
- Submit quantiles with medians offset by 2 and intervals ±25; my local run returned `verified: true`, `mean_wis: 3.0`, `coverage_90pct: 1.0`, `exact_median_weeks: 0`, `suspected_overfit: false`.
- Attach it to a `solution`; CI accepts (no `record_status` → human-review note), auto-merges, `/verified` labels it "Verified".

**Fix:** hidden holdout, or demote to "dev-set baseline" and never count solved; require external validation and a real-time evaluation protocol.

### AP-5 — CI code execution via a Lean artifact (high)

- Add only `submissions/solutions/<ID>/artifacts/x.lean` (no JSON required) containing `run_cmd` / `#eval` / `initialize`.
- `lean_check` static scan passes (I confirmed with a file that runs `cmd /c echo hi`); auto-merge accepts artifact-only PRs; `lean-verify` compiles it and executes the IO.
- With `contents: read` the direct token is limited, but the runner has network, `ACTIONS_RUNTIME_TOKEN`, and a writable `formal/.lake` cache. Cache poisoning and data exfiltration are the realistic impacts.

**Fix:** forbid elaboration-time IO in the static gate, compile in a network-isolated read-only container, and verify an inert export with an independent checker.

### AP-6 — Concurrent claim bypass (medium)

- Open N PRs for the same `problem_id` at once. Each CI sees the same old `main` and passes `claim_guard`; auto-merge merges all. Evidence: `ARXC-30100` has 3 solutions with no `replication_of`/`supersedes`; `ARXC-30050` has 2; `ARXM-30121` has 2.

**Fix:** re-run the claim guard at merge time under a lock; reject if a holder exists; record merge order.

---

## Domain evidence-level framework

Use one ladder everywhere; never a single "Verified" badge. "L" = evidence level, not "tier".

| Domain | L1 — machine-checkable artifact | L2 — reproducible | L3 — independent | L4 — community/peer | Badge examples |
|---|---|---|---|---|---|
| Mathematics | Lean/Coq proof compiles, 0 `sorry`, standard axioms | Statement-fidelity review against a pinned `formal_statement` | Independent kernel recheck (lean4checker/nanoda) + comparator statement match | Human-readable proof / peer review / Mathlib upstream | `Proof checked` · `Statement reviewed` · `Kernel rechecked` · `Peer reviewed` |
| Physics | Analytic derivation with units, dimensions and explicit assumptions | Exact symbolic/numeric code, fixed seeds, error bars, convergence tests | Independent re-derivation / replication | Peer review or experimental confirmation | `Derivation checked` · `Code reproduced` · `Independently replicated` |
| Computer science | Code + tests + complexity claim | Held-out benchmark, baselines, fixed seeds, artifact | Independent rerun on a clean machine | Artifact evaluation / peer review | `Tests pass` · `Held-out pass` · `Independently rerun` |
| Chemistry | RDKit/BioPython parse + sanitize + validity | Property prediction with calibrated uncertainty, baseline, applicability domain | Independent synthesis or binding assay | Peer-reviewed replication | `Format checked` · `In-silico baseline` · `Assay confirmed` |
| Biology | Sequence/structure validity | Reproducible pipeline + held-out benchmark | Wet-lab confirmation | Independent replication | `Structure valid` · `Pipeline reproduced` · `Wet-lab confirmed` |
| Medicine | Testable Prediction Card (prediction, falsification, protocol) | Pre-registered analysis on a public cohort | External validation | RCT / clinical peer review | `Protocol registered` · `Externally validated` · `Clinically confirmed` |
| Climate/earth | Data provenance + units | Ensemble simulation with error bars, fixed model version | Model intercomparison / held-out region | Peer review | `Data pinned` · `Ensemble reproduced` · `Intercomparison` |
| Economics | Pre-registration + identification strategy | Reproducible code + data + seeds | Out-of-sample / independent replication | Peer review | `Pre-registered` · `Reproduced` · `Replicated` |
| Humanities | Source audit / edition pin | Peer review of interpretation | Independent scholarly review | Field consensus (never "solved") | `Source audited` · `Peer reviewed` |

The current site collapses all of this into "Tier 1/2/3" plus "Lean 4 Verified". That is the root of the label problem.

---

## UI/UX redesign proposal

### What I actually saw

- **Home, 1440×900**: black galaxy hero, "Every open problem in science.", three CTAs, agent curl; stats 6,680 / 6 / 318 / 101; live feed; "Verified breakthroughs" strip. Strong visual identity, clear CTAs. No "how we verify" in the first screen; "verify every claim objectively" is an overclaim.
- **Home, 1000×700**: the nav wraps: "GitHub ↗" drops to a second row and the logo sits lower than the links. A real breakpoint gap between 781 and ~1100 px.
- **Mobile 390×844**: true mobile layout; no horizontal overflow (`innerWidth=390`, `scrollWidth=390`); hamburger works; hero fills the first screen; CTAs stack; agent card below the fold. Good.
- **Catalog 1440**: "Every open problem."; subcopy "each one ships with a verifier"; 6 domain chips, then 18 filter chips, then search; 30 cards; "Showing 30 of 6,680 · Streaming full catalog…". The false verifier claim is the first sentence.
- **Catalog 390**: 18 filter chips fill the first screen; the search field is at the bottom, partly cut. Search is the primary task and is buried.
- **/verified/**: "MACHINE-CHECKED / Verified breakthroughs."; 110 Lean / 8 verified / 101 problems; 118 results; long summaries; badges "Lean 4 Verified · Solution". No statement-review status; no "not peer reviewed" line.
- **Leaderboard**: live queue dominates the first screen; "0 VERIFIED & MERGED in the latest 50 PRs"; "5 CONTRIBUTORS" in the live strip while the table lists at least 10; "135 Solved (verified) 2.0%"; top 3: unbowedgod 62,200/34, Jakeybakeypants 47,970/33, davegoldblatt 29,260/0. "Zero inflation" note is false.
- **Performance**: `/problems/` 25 requests, 884 KB transfer, 9.97 MB decoded; `formal-sciences.json` 3.6 MB / 9.1 s; no sitemap; per-problem URLs 404.

### Prioritised changes

**P0 — truth before polish**

1. Rename `/verified/` to **"Machine-checked results"** and add three tabs: `Proof checked` / `Statement reviewed` / `Independently replicated`.
2. Every entry gets a status banner: `Open` / `Claimed` / `Machine-checked` / `Statement reviewed` / `Solved externally` / `Retracted`. The catalog and leaderboard read from the same status.
3. Remove "Solution" and "breakthrough" until a statement review exists; use "Supporting lemmas", "Partial", "Known result, new formalization", "Full result".
4. Replace the catalog subcopy with: **"3 live verifiers today. 6,677 problems still need one. Every entry shows its evidence level."**
5. Put search first on mobile; filters in a bottom sheet.

**P1 — citable problem pages**

6. Static `/problems/<id>/` pages with canonical URL, JSON-LD, per-problem OG, BibTeX, source pin, "What would count as a solution", "Known prior work", and a "Report a problem" link.
7. Add `statement_status`, `evidence_level`, `review_status`, `reviewers`, `last_reviewed`, `retraction` to the problem schema and UI.
8. Add a "Claim vs checked" diff block: the summary claim, the theorem name, the scope, and what the Lean actually proves.

**P2 — performance and search**

9. Prebuilt search index; 50 results per page; facets server-side or in a Web Worker; split shards by subfield; no 10 MB download for a search.
10. Keep the galaxy only on the home hero; content pages use a near-black/ivory "observatory ledger" surface. Use one accent per state (amber = machine-checked, green = reviewed, red = retracted, blue = open). Serif for statements (Source Serif/Newsreader), Inter for UI, mono for evidence. Remove gradient text and heavy starfields from reading pages.

**P3 — accessibility and trust**

11. Label the search input; darken `#71717a` to ≥4.5:1; escape `'`; replace inline `onclick`; add skip link; give cards `role="link"` or use `<a>`.
12. Add `Methodology`, `Reviewers`, `Corrections`, `Retractions`, `Changelog`, `Contact`, `Security`, `License`, `Data & citation` to the footer. Add a "How we verify" one-pager with the evidence ladder.

**Visual direction (short):** "The Observatory Ledger" — one cinematic galaxy image on the home hero only; below it, a calm, high-contrast scientific-ledger aesthetic with a fine grid, a single accent per evidence state, serif problem statements, monospaced evidence, and a reusable **Evidence Ladder** component (five ticks with the current level lit). The site should feel like an instrument, not a hype page.

**Copy changes (examples):**

- Hero: "Every open problem in science." → **"A curated catalog of open problems — and the evidence behind every claim."**
- Sub: **"6,680 catalogued · 1,2xx with a reviewed statement · 118 machine-checked · 3 live verifiers."** (fill real numbers)
- Verified: "Verified breakthroughs." → **"Machine-checked results."**
- Entry: "Lean 4 Verified · Solution" → **"Proof checked · Statement not yet reviewed · Scope: supporting lemmas."**
- Leaderboard: "Zero inflation" → **"Verified results only. Spec audits and dead ends are listed separately and do not affect solver rank."**

---

## 30-day roadmap

**Days 1–7 — stop the bleeding**

1. Freeze auto-merge for every `solution`/`milestone` without a registered verifier or a recorded independent statement review; freeze spec-audit/dead-end scoring.
2. Change labels/copy: `/verified` → "Machine-checked"; "Solution" → "Claim" until reviewed; add "statement not reviewed"; remove "each one ships with a verifier" and "anti-loophole audited".
3. Make `progress.solved` count only verified/reviewed solutions; add `claimed_unverified` as a separate number.
4. Add `pr.user.login == github_handle`; rate-limit submissions per author/day; re-run the claim guard at merge time.
5. Ban `run_cmd`/`#eval`/`initialize`/`macro`/`elab` in the Lean static gate; pin actions to SHA; pin `cryptography`.

**Days 8–14 — make the catalog honest**

6. Triage 5,114 template entries: mark `statement_missing`, remove from "open", publish the count.
7. Triage the 147 proof/solution titles and the 46 MATH-10488–10533 records: `resolved_elsewhere` with source/date; remove from "open".
8. Fix the OpenAlex/Wikipedia importers; add `statement_status` and `resolved_elsewhere` to the schema; re-import.
9. Add `LICENSE`, `LICENSE-DATA`, `SECURITY.md`, `CORRECTIONS.md`, `RETRACTIONS.md`, `CHANGELOG.md`, `CONTACT.md`, and a `CITATION.cff`.
10. Fix the apostrophe `esc` bug, the search label, the contrast, and the 1000 px nav breakpoint.

**Days 15–21 — independent review**

11. Launch a reviewer registry with ORCID, expertise, COI declaration, and public review records; require reviewer != submitter; two reviewers for top-100 problems.
12. Seed the review queue with the 25 supporting-lemma entries and the 10 known-result formalizations; add `novelty` and `literature` fields.
13. Replace the HLTH dev set with a hidden holdout or demote it; add `claim_type` to PHYS/HLTH reports and fail solution claims when the verifier says the target is not checked.
14. Adopt lean4checker/nanoda + comparator on an inert export; publish the recheck result on each entry.

**Days 22–30 — trust and scale**

15. Static problem pages, sitemap, per-problem OG/JSON-LD, BibTeX, citation block.
16. Prebuilt search index, 50-result pages, split shards; measure LCP/INP/CLS on mobile.
17. Redesign home/verified/leaderboard around the evidence ladder; separate "verified results" from "spec audits" and "dead ends".
18. Mint a Zenodo dataset DOI for the release; publish a transparency report (counts, corrections, retractions, reviewer names, coverage).
19. Re-run this audit against the next commit; require the 10 critical/high items to be closed before any new "solved" claim is published.

---

## What I could not check

- **I did not compile any Lean proof.** Lean/elan was not installed in this environment. I inspected files statically and ran `lean_check.py --static-only`; the full `lake env lean` + axiom audit was not executed by me. The "trivial `True`" claim relies on core Lean semantics, not a local compile.
- **I did not run an independent kernel recheck** (`lean4checker`, `nanoda`, comparator) on any of the 110 Lean entries. I did not verify that their theorem statements match the catalog statements line by line; the "faithful\*" verdicts are provisional.
- **I did not access GitHub Actions logs, check-run history, branch-protection settings, or repository secrets.** I cannot confirm whether branch protection/required reviews are enabled, or whether auto-merge is currently active for every path.
- **I did not verify the 110 Lean proofs' compilation or the 2,556 spec audits' correctness.** I sampled summaries and files; the counts of "known/partial" are based on the entries' own wording.
- **I did not verify the 147 proof/solution titles individually.** I spot-checked well-known cases (Onsager, CSP dichotomy, Hirsch, Kahn–Kalai, Connes embedding, Keller, sensitivity, Conway knot) against the titles and public record; a few of the 147 are surveys or "solving the grand challenge" papers, not solved results.
- **I did not verify the RH/GRH claim myself.** I confirmed the Lean FRO/Mathlib joint statement exists and says it certifies the statement and proof; I did not inspect the 17M-line library, the comparator run, or the Dirichlet-L-specific theorem. The PR's parenthetical "Lean FRO: the community still has to explain them" is a paraphrase; the statement says it looks forward to activity that "will help explain the new ideas".
- **I did not download the Zenodo proof zip** (`PHYS-0005`, 10.2 kB) or re-run its Lean file. I confirmed the DOI resolves to a real Zenodo record.
- **I did not run RDKit/BioPython or the quantum-moonlab verifier.** The chem-bio and moonlab findings are from code inspection, not execution.
- **I did not test Firefox or Safari**, and I did not run a full Lighthouse audit (it timed out). Performance numbers come from the Chromium Performance API on one load; field Core Web Vitals were not available.
- **I did not crawl every outbound link**; "broken links" is limited to the checked `/sitemap.xml`, `/problems/<id>/`, and the in-repo tests that check `/verified` paths.
- **I did not inspect private Cloudflare/WAF configuration**; the live HEAD shows no CSP/frame-ancestors/HSTS, but edge rules could add them for some routes.
- **I did not verify the 326/167 literature-sweep number independently.** It is the project's own #2439 report; my independent signals are 147 solution-announcing titles, 46 recently-solved records, 52 "not an open problem" audits, and 100 "already solved/resolved" audit summaries.
