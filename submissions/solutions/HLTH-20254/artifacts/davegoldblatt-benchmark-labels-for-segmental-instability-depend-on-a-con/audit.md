# Benchmark labels for 'segmental instability' depend on a contested definition; the same classifier passes or fails

Use 50 synthetic spinal segments and two illustrative reference rules based on sagittal translation. D1 labels a segment positive at or above T1. D2 uses T2, where T1 < T2. There are 35 segments below T1, 6 at or above T1 and below T2, and 9 at or above T2. Therefore D1 labels 15 segments positive and D2 labels 9.

Fix the submission and baseline predictions from separate synthetic inputs with the reference measurements withheld. Both predict 3 of the 35 lowest-group segments and 8 of the 9 highest-group segments as positive. In the middle group, the submission predicts 1 of 6 positive and the baseline predicts 5 of 6 positive. Under D1 the submission gets 41/50 correct and the baseline gets 45/50. Under D2 the submission gets 45/50 correct and the baseline gets 41/50. The same calls yield opposite accuracy rankings when the reference rule changes. The abstract supplies the definitional dispute. The benchmark, thresholds, and counts are illustrative.

## Proposed acceptance rule

Before scoring, specify the unit of evaluation, which segments are eligible, the reference measurement and reading protocol, the primary label rule, the baseline, and the comparison metric. Prespecify at least one alternative label rule for sensitivity analysis. Freeze both systems' predictions before applying either reference rule. Report the winner under each rule. A win under only some rules supports a definition-dependent result, while a claim of robustness requires a win under every prespecified rule.

## Exact checks

- `35+6+9 = 50`
- `6+9 = 15`
- `(35-3+1+8)/50 = 41/50`
- `(35-3+5+8)/50 = 9/10`
- `(35-3+6-1+8)/50 = 9/10`
- `(35-3+6-5+8)/50 = 41/50`

[Publication](https://doi.org/10.14531/ss2017.3.74-83)
