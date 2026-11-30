# FORM-20812 Specification Audit: Endogenous Outcomes, Sizing-Unit Mismatch & Tier-1 Verifier Mismatch

## 1. Primary-Source Provenance & Verification Boundary

- **Catalog record (`web/data/shards/formal-sciences.json`, checked at commit `b85742e2961a36d117d7f582c92b353e4e8127ad`):**
  - Title: *Software Cost Estimation: Open Problems and Research Opportunities*
  - Statement: `"Peer-reviewed open frontier (2026, 0 citations) in Computer Science › Software Engineering. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs."`
  - Verification fields: `tier1_formal`, `exact_numeric_verifier`, `verifiers/pending/form-20812` (absent on disk and absent from `VERIFIER_MAP`).
  - Criteria: `"Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR."`
- **DataCite (`10.13140/rg.2.2.20302.22087`) & OpenAlex (`W7239404446`):**
  - DataCite records creator Srinivasa Gopal, publisher `Unpublished`, specific `resourceType: Presentation` (`resourceTypeGeneral: Text`), and registration timestamp `2026-11-24T06:38:55Z`.
  - OpenAlex `primary_location` has `source: null`, `is_accepted: false`, and `is_published: false`, with top-level `reviewed_by_count: 0`, `cited_by_count: 0`, and `has_fulltext: false`.
  - We found no corroboration for the catalog's `"Peer-reviewed"` label in these sources.
  - A live GET of `https://doi.org/10.13140/rg.2.2.20302.22087` redirected to ResearchGate and returned HTTP 403, so its deposited bytes could not be compared byte for byte.
- **Public ISBSG Presentation PDF (ISBSG event page dated 19 November 2026, retrieved 30 November 2026):**
  - Event page: `https://www.isbsg.org/2026/11/19/software-cost-estimation-4/` (accompanying talk video: `https://youtu.be/MY3N1kUMKHQ`, duration `PT34M34S`).
  - PDF URL: `https://www.isbsg.org/wp-content/uploads/2026/11/Conf26-Cost-Estimation-final-Srinivasa-Gopal.pdf`.
  - Byte length: `1,155,722`; SHA-256: `c0412665a0e379d979e62100734b4417b07f41c75a1e5a4b101a32f34509e6fa`; 25 pages.
  - Embedded PDF Info and XMP Title carry an unrelated title (`"Big Data for Software Engineering Estimation: Pros and Cons"`), whereas Slide 1 displays `"Software Cost Estimation: Open Problems and Research Opportunities"`. Slide 6 invites readers to click four source labels for historical cancellation reports, but the PDF contains zero link annotations on Slide 6 (all nine link annotations appear on Slide 2 pointing to the author's society website).
  - Across all 25 slides, the worked estimates and forecast scenarios are illustrative or unverified single-case teaching examples without reproducible logs (Slide 10 labels its `+80 h` recruitment variance `"Observed"` without underlying records; Slide 6 separately cites four historical escalation cases—three abandoned/cancelled and the ASX CHESS replacement paused with costs written down). The deck proposes empirical studies and controlled trials on development tasks/teams rather than stating a formal theorem, exact conjecture, or frozen benchmark for `exact_numeric_verifier`.

## 2. Scope Boundary with Prior Audit (PR #1211)

- Prior open audit `FORM-20812/unbowedgod-spec-audit-cost-estimation-time-cutoff` ([PR #1211](https://github.com/Okidoki9903/unsolved-science/pull/1211)) noted that the ResearchGate full text was unavailable and audited **temporal feature-availability / lookahead leakage** on predictor–corrector updates (proposing background indexing, a frozen cohort, predeclared snapshots, held-out time split, and same-snapshot MAE baselines).
- This audit inspects the matching public 25-slide ISBSG deck and the public ISBSG sample workbook (`ISBSG-DE-Release-Oct-2025-V4-sample.zip`, SHA-256 `1410840b84ae34cc4553e41247b3e9e2aeb2c36d3772ee49270e4999662ef438`), documenting **structurally distinct loopholes—policy-endogenous outcomes, causal non-identification under strictly ordered schedules, and Slide 8's sizing-unit mismatch—that are not resolved by temporal ordering alone**.

## 3. Distinct Loopholes & Machine-Checked Lean 4.36.0 Witnesses

All mathematical witnesses below are verified without `sorry`, `admit`, custom axioms, or `native_decide` in `CostPolicyWitnesses.lean` under Lean 4.36.0 (`tools/lean_check.py --require-compile`).

### 3.1 Performative Target-Chasing (`targetChasingGivesZeroError`, `targetChasingHidesAnyError`, `targetChasingHidesTrueError`)
- On Slides 17, 19, and 23, forecasts drive managerial interventions (resource replacement, styling-specialist engagement, scope/delivery adjustments), contrasted with comparative illustrative scenarios on Slides 18 and 24.
- Under an outcome definition without fixed-scope and acceptance enforcement, a manager who stops at `f` when `f < C` (omitting scope) or pads effort to `f` when `f > C` yields recorded effort `min(C, f) + max(0, f - C) = f` (written with saturating `Nat` subtraction in Lean) and **exact `absoluteError = 0` for every `f`**, hiding arbitrary fixed-scope error `gap = |f - C|` (proved universally in `targetChasingHidesAnyError`).

### 3.2 Closed-Loop Causal Non-Identification (`observedLogsDoNotIdentifyReworkChange`, `observedLogsDoNotIdentifyCostChange`, `timedLogsDoNotIdentifyChanges`, `exactObservedContrasts`)
- Slide 23 asks to evaluate forecast error alongside `"whether corrective actions reduce rework"`.
- Scope of the formal theorem: in a two-potential-outcome model under consistency (fixed unit scale: base `10`, intervention cost `2`, plus potential rework), **without assumptions linking assignment to potential outcomes**, no function of the four-field factual log `(forecast, acted, realizedRework, realizedCost)` — even when augmented with any shared strictly ordered schedule `forecastAt < decisionAt < outcomeAt` (the Lean model leaves forecast-time feature sets unconstrained and tests identification from the factual log and schedule alone) — can recover finite-world total rework change or total-cost change across all worlds.
- Witness worlds `helpful` and `harmful` share the exact same factual log `[(26, false, 20, 30), (26, true, 10, 22)]`, identical signed forecast errors `[-4, 4]`, identical `totalForecastError = 8` (`MAE = 4`), and identical naive treated-minus-untreated contrasts (`-10` rework, `-8` total cost), yet opposite true total rework effects (`-10` vs `+10`, mean `-5` vs `+5`) and opposite total-cost effects (`-6` vs `+14`, mean `-3` vs `+7`).

### 3.3 Concrete Forecast-Accuracy vs Realized-Cost Ranking Reversal (`forecastVsCostRankingReversal`)
- In a concrete pair of fixed-scope scenarios with usual-practice cost `100`, a passive exact forecaster (`f = 100`) achieves factual error `0` and cost `100`. A trigger forecast (`f = 120`, error `20` against usual practice) prompting a helpful correction (saving `30` at cost `5`) lowers realized cost to `75 < 100` while raising its factual error under the controlled regime to `45 > 0`; under a wasteful correction (saving `0`, costing `15`), both realized cost (`115 > 100`) and factual error (`5 > 0`) worsen.

### 3.4 Formalizing Why Specific AI-Coding Controls Must Be Mandatory (`existsLocDensityReversal`, `defectDensityReversal`, `effortRankReversal`, `adoptionMixReversesComparison`)
- Gopal's deck already distinguishes active work from waiting time (Slides 15–16) and already calls for common scope/acceptance, random assignment, capability stratification, per-phase effort, both defect denominators (`Defects/FP` and `Defects/KLOC`), and 95% CIs (Slide 21). Our three Lean witnesses show formally why omitting those specific denominator, phase/waiting, or stratification controls creates exact sign-reversal loopholes:
  - **LOC inflation (`existsLocDensityReversal`, `defectDensityReversal`):** For *any* `0 < d0 < d1`, `0 < l0`, `0 < fp`, there exists a strictly larger `l1 > l0` that lowers `Defects/LOC` while raising `Defects/FP` (e.g., `10/1000 → 15/2000` lowers Defects/KLOC `10 → 7.5` while raising Defects/FP `0.10 → 0.15`).
  - **Phase-shifting & serial waiting (`effortRankReversal`):** Coding hours drop (`8 → 4`) and single-worker serial elapsed time drops (`16 → 14`) while review/test/rework (`1/1/1 → 3/3/3`) push total active effort up (`11 → 13`).
  - **Observational pooling (`adoptionMixReversesComparison`):** Unbalanced task-mix adoption yields pooled AI mean `2.8 h < 8.2 h` manual even though AI is `+1 h` slower in both strata (`2 > 1` easy, `10 > 9` hard).

### 3.5 Slide 8 Worked Analogy: Workbook Audit & Unreconciled COSMIC-vs-IFPUG Sizing Mismatch (`selectedWbsPertAnalogyArithmetic`, `illustrativeRounding`)
- Auditing `Sheet1!M28:V28`, `AL28:AM28`, and header comments `N4/P4/U4/V4` in `ISBSG-DE-Release-Oct-2025-V4-sample.zip` (row 28 = project ID `52982`, Business Application, New Development) shows:
  - `M28 = COSMIC` (`BZ28`/`CA28` also COSMIC), `N28 = 422` CFP, `P28 = 422` ("Adjusted Function Points"), `Q28 = 1`, `R28 = S28 = T28 = 2752` (`AL28 = "Staff hours (recorded)"`, `AM28 = 1` for development-team resource level 1), and stored PDR `U28 = V28 = 6.5` (Slide 8 recomputes `2752 / 422 = 1376/211 ≈ 6.52`).
  - Both workbook comment `P4` and *ISBSG Release 2017 R1 Field Descriptions* (p. 3) state: *"For COSMIC & FiSMA counts the adjusted functional size is not applicable."*
  - Thus a populated AFP cell (`P28 = 422`, `Q28 = 1`) does not establish an IFPUG measurement or conversion. Slide 8 multiplies the peer's COSMIC ratio (`2752 staff-hours / 422 CFP`) directly by an IFPUG-style target count (`56 × 0.95 = 53.2` adjusted FP) with no documented reconciliation. Exact arithmetic consistency (`selectedWbsPertAnalogyArithmetic`, `illustrativeRounding`) does not resolve this dimensional mismatch (nor does Basic COCOMO's approximate fractional exponent `2.4 × 0.9^1.05 × 160 ≈ 343.784 h`).

## 4. Recommended Catalog & Protocol Fixes

1. **Catalog governance:** Remove the uncorroborated `"Peer-reviewed"` label from `FORM-20812`, keep the ITConf26 deck as background context outside ranked `tier1_formal` challenges, and withdraw `tier1_formal` / `exact_numeric_verifier` unless an independently well-posed formal proposition is added.
2. **Valid schema separation (carrying forward PR #1211's pre-decision feature-availability and held-out time-split controls):**
   - **Archival forecasting benchmark (`tier2_simulation` + `docker_benchmark` or `python_simulator`, only once a labeled held-out replay cohort exists):** Separately specify the versioned scored cohort (with accessible licensing), target outcome (e.g., actual active staff-hours at declared scope), horizon, fixed reference policy (e.g., concealed shadow-mode forecasts), frozen same-horizon comparator forecast, and harmonized sizing method (prefer a common method—remeasuring in CFP or matching `56` unadjusted IFPUG-style FP against unadjusted IFPUG peers—or document any conversion's calibration domain and uncertainty).
   - **Prospective closed-loop policy evaluation (`tier3_hybrid_lab` + `protocol_peer_review`):** Define the estimand at random assignment to the full alert-and-intervention policy versus usual practice, enforce scope/acceptance and quality guardrails, retain cancelled and deferred tasks by assignment, and define "false alarms" via a blinded observable cause/adjudication endpoint while analyzing overrun reduction across assigned groups.
   - **Prospective AI-assisted coding trial (`tier3_hybrid_lab` + `protocol_peer_review`):** Prespecify the primary estimands (e.g., stratified average treatment effect on delivered-scope active staff-hours and confirmed defects per FP) and enforce the controls already outlined on Slides 15–16 and 21 plus prespecified stratum weights, clustering/contamination controls, follow-up horizons, delivered-scope/quality gates, and cancellation outcomes.
