# HUM-20055 intake and identifiability audit

HUM-20055 records a completed observational study of classroom discourse. In the title, *open questions* means prompts teachers ask students without a predetermined answer. The intake script uses that phrase as a discovery filter, takes the first viable topic crosswalk match, and generates an open-problem statement from publication metadata. The DOI-constrained discovery query identifies OpenAlex work `W3215792879`. This reproduces the work's eligibility under the filter. Its original import history is unrecorded. The catalog entry needs a source-located unresolved target and an acceptance rule to qualify for frontier status. [Article DOI](https://doi.org/10.1080/20004508.2021.1985247) · [NVA article record](https://nva.sikt.no/registration/0198cc5f9ff9-47830a70-3d69-4dd1-95dc-82e111345ec8) · [Pinned intake code](https://raw.githubusercontent.com/Okidoki9903/unsolved-science/b85742e2961a36d117d7f582c92b353e4e8127ad/scripts/ingest_massive.py)

The catalog at `b85742e2961a36d117d7f582c92b353e4e8127ad` routes `T12184` to Literary Theory & Criticism. OpenAlex moved this topic, *Linguistics and Education Research*, from Literature and Literary Theory (`1208`) to Education (`3304`) on **6 November 2026**. The recorded SciNET crosswalk still uses the earlier routing. A separately specified prospective literacy benchmark could be reviewed under `education__language-literacy-education`. [Pinned catalog](https://raw.githubusercontent.com/Okidoki9903/unsolved-science/b85742e2961a36d117d7f582c92b353e4e8127ad/web/data/shards/arts-humanities.json) · [OpenAlex hierarchy history](https://help.openalex.org/data/topic-hierarchy-changes/#moved-6-november-2026) · [Pinned SciNET crosswalk](https://raw.githubusercontent.com/lukasalthoff/scinet/f8527fc5685555d703f578a67e35507582712ed9/data/openalex_topic_subfield_mapping.csv)

PR #878 first audited the class-management denominators and illustrated an equal-teacher weighting reversal. This submission cites that work and checks full function coverage, exposure, design aliasing, and coding identifiability. The fetched catalog base had no merged HUM-20055 audit. An open or unmerged companion PR is cited by URL. Once its audit appears on the comparison base, use the merged submission's canonical ID in `acknowledges`. [PR #878](https://github.com/Okidoki9903/unsolved-science/pull/878)

## Offline replay

Run from this directory or pass a path to the script. `hum20055_audit.py` runs offline on published aggregates and synthetic inputs with Python 3.10+ and the standard library. The audit performs no file reads or writes or network calls.

```sh
python3.12 -B hum20055_audit.py --check
python3.12 -B -O hum20055_audit.py --check
python3.12 -B hum20055_audit.py --check --json
python3.12 -B hum20055_audit.py --grid
python3.12 -B hum20055_audit.py --mc --reps 1000
```

With no flags, the script runs the same nine exact checks as `--check`. Checks raise explicit errors under normal and optimized Python. `--grid` outputs the full 28-cell exact rejection grid (including the four cells already reported by `--check`) and normal-approximation power scenarios. `--mc` adds simulated counts, the seed and replicate count for each cell, and Monte Carlo error. It defaults to 50,000 replicates per cell, with 1,000 as the minimum and `--mc` required when supplying `--reps`. Seeds are `20055 + 14 * frame_index + 7 * unit_index + icc_index`, in open/all, teacher/lesson, and ascending ICC order. Use CPython 3.12 to replay the binomial generator used for the reported validation. `--json` works with each mode and gives exact fractions as strings. With `--check` it returns the nine check names listed in the submission payload.

## Published design and counts

Page numbers use the printed online-first pagination. Dataset A observes grade 3. Dataset B observes grades 1–2 at one school selected for its tablet use. Its whole-class segments surround digital writing. Cohort membership bundles school and grade and does not measure tablet exposure per question. The paper describes both researchers coding the material, with a third researcher control-coding 110 questions, described as approximately 30%. The reported Cohen's κ values are 0.87 for openness and 0.86 for function. The released aggregates leave the sampling frame and paired coder counts unspecified. Page 7 describes informed consent, anonymized reporting, ten-year consent for reuse, and researcher-only access to the securely archived data. The public NVA release supplies the paper. [Paper, pp. 5–7 and 9 (NVA article record)](https://nva.sikt.no/registration/0198cc5f9ff9-47830a70-3d69-4dd1-95dc-82e111345ec8)

| Printed source | Count | A | B | Combined |
| --- | --- | ---: | ---: | ---: |
| p. 6, Table 1 | Schools | 3 | 1 | 4 |
| p. 6, Table 1 | Teachers | 5 | 2 | 7 |
| p. 6, Table 1 | Lessons | 20 | 12 | 32 |
| p. 6, Table 1 | Whole-class teaching minutes | 222 | 158 | 380 |
| p. 9, Table 3 | Open questions | 161 | 201 | 362 |
| p. 9, Table 3 | Closed questions | 181 | 199 | 380 |
| p. 9, Table 3 | All questions | 342 | 400 | 742 |

Combined question counts are calculated from the two printed columns.

| p. 10, Table 4 function | A | B |
| --- | ---: | ---: |
| Class management | 68 | 77 |
| Factual elicitation | 2 | 13 |
| Cued elicitation | 3 | 15 |
| Building on content | 5 | 11 |
| Building on thinking | 39 | 50 |
| Recapping | 22 | 11 |
| Practicing skills | 0 | 0 |
| Checking prior knowledge | 2 | 3 |
| Developing vocabulary | 9 | 5 |
| Checking understanding | 4 | 6 |
| Developing reflection | 4 | 10 |
| **Sum of displayed rows** | **158** | **201** |
| **Printed total** | **161** | **201** |

Page 7 describes assigning one primary function to each open question and notes that the functions can overlap. If the 161 A items are the eligible frame and the displayed rows count every assignment, let `U` count uncovered items and `E` count assignments beyond the first per item. Then `158 = 161 − U + E`, so `U = 3 + E`. At most one label per question gives exactly three uncovered A items and full B coverage under the same assumptions. With multiple labels, extra assignments can offset uncovered items in both arms. A printed error, an omitted count, or a different inclusion rule could also account for the displayed gap.

Tables 1 and 3 give pooled open-question rates of **161/222 = 0.7252** for A and **201/158 = 1.2722** for B per whole-class minute. The p. 9 prose reports **1.3** and **1.7**, respectively. Pooled all-question rates are `57/37 = 1.5405` and `200/79 = 2.5316`. A different exposure or averaging rule could change the rates. The published aggregates leave such a rule unreconciled.

For the school-cohort certificate, take columns `[1, I(B), I(B's school)]`. The three A schools give rows `(1, 0, 0)` and B's one school gives `(1, 1, 1)`. The last two columns coincide, and the minor over the first two columns and an A and B row has determinant 1. The rank is exactly 2. Repeating rows for teachers, lessons, or questions preserves the rank, and the grades 1–2 indicator also equals `I(B)`. School fixed effects therefore leave no separately estimable cohort coefficient.

## Synthetic inference and coding checks

- A hypothetical uniform 5-vs-2 teacher allocation has 21 assignments. The attainable doubled-tail floor is `2/21`, and the attainable absolute-statistic floor is `1/21`. The checked B-minus-A extremes are `101/200` and `−223/1000`. Balanced allocations have distinct feasible complements that tie in absolute value. With fixed arm sizes across two labeled arms, seven units provide at most `comb(7,3) = 35` allocations, below the 40 needed for deterministic rejection at 5% with the doubled-tail rule. The published cohorts were observed in their regular instruction and supply no assignment distribution. [Inclusive permutation tails](https://arxiv.org/abs/1411.7565)
- Under the synthetic beta-binomial teacher-cluster model, a nominal 5% pooled two-proportion test rejects **33.720%** of the time in the open-question frame and **47.661%** in the all-question frame at teacher ICC `0.05`. At ICC zero the corresponding rates are `4.982%` and `5.016%`. The scenarios use a common positive probability of `2/5`, independent clusters and arms, and equal-as-possible cluster sizes within each arm. A separate grid uses independent lessons. These calculations assume synthetic dependence and supply no estimate of the observed classrooms' ICC or test size. The planning rows are normal approximations for hypothetical recruitment.
- For the two-coder example, the observed production contrast is **+2.28 pp**. The same four paired probabilities per arm are compatible with reference contrasts of **−2.00 pp** and **+2.485 pp**. This holds under the checked conditionally independent coder models. A second example keeps raw agreement fixed at 90% while changing the chance-corrected coefficients. Agreement summaries alone leave accuracy relative to the reference standard unidentified.
- Four simple random item samples from fixed production-label strata give a simultaneous finite reference contrast interval of **[−17.60, +13.82] pp** relative to adjudication. The inversion uses inclusive hypergeometric tails and a union bound for at least 95% simultaneous coverage. The separate hypothetical rectangular rate boxes give a sharp Rogan–Gladen contrast projection of **exact `[−4951/49500, 7981/102125]` (approximately `[−10.00, +7.81] pp`)** under a positive Youden index and a feasible product of the arm boxes. Both intervals span zero. [Rogan and Gladen](https://pubmed.ncbi.nlm.nih.gov/623091/)

## Acceptance criteria for a future catalog or benchmark change

1. A shared intake gate should cover both OpenAlex intake routes, preserve the DOI, problem ID and contribution history, and require a source-located unresolved target and evidence rule before frontier promotion. Test a positive case with a stated target and reviewable acceptance rule and a negative case with a title or completed research question alone. Use this article as source provenance and a negative intake fixture. [Secondary intake route](https://raw.githubusercontent.com/Okidoki9903/unsolved-science/b85742e2961a36d117d7f582c92b353e4e8127ad/scripts/ingest_open_problems.py)
2. Preregister the frame, segmentation, context window, activity and cluster structure, primary label rule, and exclusions. Use a compatible licensed corpus or a newly authorized corpus with controlled review. Freeze the codebook before holdout evaluation. Reconcile every eligible item's disposition and logged exposure. Report agreement cross-tabs, class coverage and adjudicated reference labels under a documented sampling design. Require the simultaneous projected interval to clear zero for a directional claim, or the preregistered practical margin for a claim of practical importance. When the estimand is conditional on true openness, validate production-closed items as well.
3. Declare the unit of inference, estimand and target population. Justify cluster-valid uncertainty and, for a sharp-null assignment test, specify the actual allocation support and statistic. Verify attainable resolution and prospective power for the intended design, including any separate weak-null analysis. A claim about literacy gains requires its own student endpoint and design, with a missingness and multiplicity plan.

The offline checks certify the fixture arithmetic. The article supplies the published aggregates. Assignment, clustered-label and calibration results describe their specified synthetic models.
