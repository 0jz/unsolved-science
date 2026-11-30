# TrueCT: pin the endpoint, then pin the scale

**Scope:** spec audit of HLTH-20131 using published rounded score summaries. No
sinograms, reconstructions, new participants, or clinical performance claims.

## Official endpoint is not the retrospective analyses

The [TrueCT report, §2.5 and Table 3](https://doi.org/10.1002/mp.17619) and the
[AAPM results](https://www.aapm.org/GrandChallenge/TrueCT/winners.asp) identify
the original overall ranking: orient SSIM and RMSE to be higher-is-better,
min-max normalize each within disease type over submitted cases and methods,
and average the two metrics within each disease and then the three diseases.
Detectability and volume accuracy are post-challenge analyses, not inputs to
the official ranking. Use the six relevant cells rather than treating the
printed Table 3 “Avg.” rows as official disease scores.

Endpoint substitution changes the conclusion. C beats B on both liver
metrics (0.70 vs 0.60 for SSIM and 0.85 vs 0.73 for oriented RMSE), but loses
overall. A “beats baseline” claim must name the endpoint, rather than picking
a disease or auxiliary metric after seeing the results.

## Sensitivity of the actual reported B and C summaries

This builds on [Dave Goldblatt's audit in PR #1843](https://github.com/Okidoki9903/unsolved-science/pull/1843),
which establishes generic entrant-dependent scaling with an illustrative
RMSE/detectability example. Here the inputs are the real published score
means for the official SSIM/RMSE leaderboard and the sensitivity analysis
includes their rounding uncertainty.

Under range expansion, any fixed pairwise difference in a normalized mean
is multiplied by old range divided by new range. This follows by subtraction
of two affine rescalings, even if the offset differs. In the published cells,
the B-minus-C differences for the three diseases are (+0.04, +0.10),
(+0.16, +0.04), and (-0.10, -0.12). Their official weighted mean is
+0.0200 from the rounded inputs. Its worst-case rounding interval is
[+0.0100, +0.0300].

Keep all favorable endpoints fixed. Hypothetically double only the two
emphysema and two lung-lesion ranges at their unfavorable endpoints, leaving
liver unchanged. For example, using the printed Table 3 extrema to illustrate
the scale, the two SSIM minima become about -0.34 and -0.14; the two RMSE
maxima become about 295.8 and 729.4 HU. These are hypothetical score
extrema within the numerical SSIM range and positive RMSE, not a claim
that any single reconstructed scan achieves them together. The test uses
exact doubling of the unrounded ranges rather than these approximate
raw endpoint values. B-minus-C becomes -0.00833, with worst-case rounding
interval [-0.0150, -0.00167]. Neither existing method changes.

## Acceptance test for a reusable benchmark

Use fixed case IDs, strata, regions, metric versions, disease weights and
pre-announced positive-width normalization ranges. Rerun the declared
baseline with the same evaluator and report the two native metrics by
disease. For a score outside a frozen range, predefine the rule (e.g. allow
linear extrapolation without silently recalibrating). Explicitly reject
missing cases rather than changing the denominator. Require a regression
test that retaining or removing another method has no effect on a fixed
pair's score difference. Report detectability and volume separately, without
inferring clinical benefit from this ranking test.

Run the exact-arithmetic validation with:
```bash
python3 submissions/solutions/HLTH-20131/artifacts/elsianai-truect-ranking-sensitivity.py
```
