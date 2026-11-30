# HLTH-20095: signed displacement and an honest validation split

This follows the localization audit in [#1163](https://github.com/Okidoki9903/unsolved-science/pull/1163) without changing its metrics. The NRM2018 task evaluates both **where binding decreases** and **how much it decreases**. Correct masks (even with Jaccard and per-ROI recall equal to one) cannot establish correct effect estimates. The published challenge already compares localization and displacement error separately; this audit turns that distinction into a test for the proposed benchmark, not a criticism of the original study.

## Acceptance fixture

On one synthetic scan pair, assign baseline binding potential of one in each of the six ROIs, and use the published reductions of 27%, 27%, 21%, 18%, 18%, and 18% (Table 1). Hold the submitted localization mask identical across three predictions and vary only their paired binding estimates. Define signed reduction as 100 × (1 − displaced / baseline).

| Quantitative prediction | MAE, percentage points | RMSE, percentage points | Nonpositive calls |
|---|---:|---:|---:|
| Exact signed reduction | 0 | 0 | 0/6 |
| No change | 21.5 | 21.8746 | 6/6 |
| Same absolute effect, opposite sign | 43.0 | 43.7493 | 6/6 |

Absolute magnitudes alone cannot distinguish the first and last rows. Dropping the three 18% ROIs from a submission must not remove their error from the denominator. The reference scorer rejects missing, duplicate, or extra pair/ROI keys, nonfinite values and invalid baselines. It reports each ROI separately in addition to pair/ROI-weighted errors. This input contract uses paired means over the same evaluator-defined region, then takes their ratio; it is not an implementation of the original voxelwise analysis.

```sh
python3 submissions/solutions/HLTH-20095/artifacts/elsianai-pet-signed-displacement.py --self-test
```

For explicit input, pass `--reference reference.json --prediction prediction.json`. Each JSON file is a list. The reference rows have `pair`, `roi` (integer 1–6), and `target_pp`. Prediction rows have `pair`, `roi`, `baseline_bpnd`, and `displaced_bpnd`. Complete keys must match. This is a scorer for positive-target ROIs and not a localization scorer. The upstream image-to-map pipeline, authoritative masks, spatial alignment and extra-region false positives are outside this script.

## Data-use guardrail

The paper publishes the six ROI reductions and the dataset releases displacement-mask derivatives. An oracle can hard-code the six reductions and pass the public ROI fixture without reading any PET data; the fixture's exact row is an intentional oracle. A subject-only split over this public release does not make the published targets secret. Treat public cases as reproduction/smoke tests. For a method-comparison claim, freeze the pipeline before evaluation and use independently generated blinded simulations with concealed region locations and magnitudes, plus no-change controls. The evaluator should derive quantitative estimates from submitted paired maps on the fixed evaluation grid, retain localization and extra-region false positives as separate scores, and include a no-change or simple model baseline. No scans or masks are redistributed, and this contribution does not claim a new imaging model, a result on actual scans, or clinical validity.

Sources: [paper and Table 1](https://doi.org/10.1177/0271678X211015101); [dataset release](https://openneuro.org/datasets/ds001705/versions/1.0.0).
