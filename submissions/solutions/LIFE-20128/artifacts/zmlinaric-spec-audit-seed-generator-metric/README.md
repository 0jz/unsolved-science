# LIFE-20128 spec-audit evidence: generator, seed and metric dependence

This folder supports a **spec audit**. It is **not** a solution claim for LIFE-20128.

The catalog criterion is "Reproducible simulation or fixed-seed benchmark container objectively beating the public
baseline". The merged audit `LIFE-20128/unbowedgod-spec-audit-arachnid-microbiota-benchmark` already records that no baseline or scoring target is named. This audit asks a
different question: if a baseline were named, would a contributor-authored, fixed-seed simulation make "beating" it
objective? The script measures how the answer depends on three things the criterion leaves to the submitter:
the generator settings, the seed, and the scalar used to define "beats".

## What is simulated

Two-group differential-abundance testing on sparse, compositional 16S-like count tables. This is the methodological
issue the source editorial itself raises (normalisation / sampling fraction changes the set of differentially abundant
taxa; doi:10.3389/frchs.2023.1215831).

- 200 taxa, 20 vs 20 samples; taxon 0 holds 90% of absolute load in group 1 (endosymbiont-like).
- 20 truly differential taxa with |log2 fold change| = 2 in absolute abundance; truth is defined on absolute abundance.
- Counts are multinomial draws at log-normal sequencing depth (median 20000 reads in group 1).
- Grid (8 cells): dominant-taxon load in group 2 x1 or x10; depth equal or 10-fold lower in group 2; effects balanced or all upward.
- 400 independent seeds per cell (master seed 20128).
- Methods, each followed by a two-sided Wilcoxon rank-sum test and Benjamini-Hochberg at 0.05:
  `TSS-W` relative abundance (taken as the baseline), `RAR-W` rarefaction to the minimum depth, `CLR-W` centred log-ratio with pseudocount 0.5.
- "FDR violation" is declared only when the one-sided 95% lower bound of the mean false discovery proportion exceeds 0.05.

## Limits (read before using any number)

- The generator is synthetic. Its parameters are explicit design choices. They are not fitted to any real arachnid
  dataset, and nothing here is a statement about real tick, mite or spider microbiota.
- The three methods are simple stand-ins, not ALDEx2, ANCOM-BC or DESeq2.
- Point (4) of the audit (absolute versus relative estimand) is a logical remark and is not simulated.
- Monte-Carlo streams can change between numpy versions; the hash below holds for the listed environment.

## Reproduce

```
python da_audit.py     # about 1 minute, writes da_audit_results.json
```

Environment used: Python 3.11.16, numpy 2.4.6, scipy 1.17.1. Two consecutive runs gave byte-identical output.
`results_sha256_excluding_environment` = `c0cc7efb582f40a11694575805624f19b4aba3f09cf8ee00ba2928a204f3a82f`

## Results

Per cell and method:

| cell | dominant load (g2/g1) | depth ratio (g1/g2) | effects | method | FDR (mean FDP) | FDR 95% lower | power | F1 | FDR violation |
|---|---|---|---|---|---|---|---|---|---|
| 0 | x1 | 1 | balanced | TSS-W | 0.037 | 0.031 | 0.794 | 0.866 | no |
| 0 | x1 | 1 | balanced | RAR-W | 0.034 | 0.029 | 0.687 | 0.795 | no |
| 0 | x1 | 1 | balanced | CLR-W | 0.034 | 0.030 | 0.823 | 0.886 | no |
| 1 | x1 | 1 | all_up | TSS-W | 0.041 | 0.035 | 0.891 | 0.921 | no |
| 1 | x1 | 1 | all_up | RAR-W | 0.037 | 0.032 | 0.806 | 0.872 | no |
| 1 | x1 | 1 | all_up | CLR-W | 0.101 | 0.095 | 0.886 | 0.889 | yes |
| 2 | x1 | 10 | balanced | TSS-W | 0.794 | 0.790 | 0.704 | 0.315 | yes |
| 2 | x1 | 10 | balanced | RAR-W | 0.015 | 0.010 | 0.187 | 0.299 | no |
| 2 | x1 | 10 | balanced | CLR-W | 0.871 | 0.869 | 0.689 | 0.217 | yes |
| 3 | x1 | 10 | all_up | TSS-W | 0.847 | 0.842 | 0.480 | 0.229 | yes |
| 3 | x1 | 10 | all_up | RAR-W | 0.024 | 0.019 | 0.309 | 0.449 | no |
| 3 | x1 | 10 | all_up | CLR-W | 0.886 | 0.883 | 0.622 | 0.193 | yes |
| 4 | x10 | 1 | balanced | TSS-W | 0.909 | 0.908 | 0.798 | 0.164 | yes |
| 4 | x10 | 1 | balanced | RAR-W | 0.911 | 0.910 | 0.721 | 0.158 | yes |
| 4 | x10 | 1 | balanced | CLR-W | 0.850 | 0.847 | 0.725 | 0.248 | yes |
| 5 | x10 | 1 | all_up | TSS-W | 0.927 | 0.926 | 0.627 | 0.130 | yes |
| 5 | x10 | 1 | all_up | RAR-W | 0.934 | 0.933 | 0.523 | 0.117 | yes |
| 5 | x10 | 1 | all_up | CLR-W | 0.862 | 0.859 | 0.688 | 0.230 | yes |
| 6 | x10 | 10 | balanced | TSS-W | 0.898 | 0.898 | 0.933 | 0.184 | yes |
| 6 | x10 | 10 | balanced | RAR-W | 0.907 | 0.905 | 0.289 | 0.139 | yes |
| 6 | x10 | 10 | balanced | CLR-W | 0.901 | 0.900 | 0.707 | 0.174 | yes |
| 7 | x10 | 10 | all_up | TSS-W | 0.904 | 0.903 | 0.878 | 0.173 | yes |
| 7 | x10 | 10 | all_up | RAR-W | 0.951 | 0.949 | 0.147 | 0.073 | yes |
| 7 | x10 | 10 | all_up | CLR-W | 0.909 | 0.908 | 0.643 | 0.159 | yes |

Winner per cell under three definitions of "beats":

| cell | winner by raw power | winner by F1 | winner by power among methods without FDR violation |
|---|---|---|---|
| 0 | CLR-W | CLR-W | CLR-W |
| 1 | TSS-W | TSS-W | TSS-W |
| 2 | TSS-W | TSS-W | RAR-W |
| 3 | CLR-W | RAR-W | RAR-W |
| 4 | TSS-W | CLR-W | none qualifies |
| 5 | CLR-W | CLR-W | none qualifies |
| 6 | TSS-W | TSS-W | none qualifies |
| 7 | TSS-W | TSS-W | none qualifies |

Single-seed outcomes against the baseline (paired on F1):

| cell | challenger | mean F1 difference vs TSS-W (95% CI) | single seeds where challenger strictly wins | P(at least one winning seed in 10) |
|---|---|---|---|---|
| 0 | RAR-W | -0.071 (-0.077, -0.065) | 6.0% | 0.461 |
| 0 | CLR-W | +0.019 (+0.014, +0.024) | 52.2% | 0.999 |
| 1 | RAR-W | -0.049 (-0.054, -0.044) | 9.0% | 0.611 |
| 1 | CLR-W | -0.032 (-0.038, -0.027) | 18.2% | 0.867 |
| 2 | RAR-W | -0.015 (-0.029, -0.002) | 45.2% | 0.998 |
| 2 | CLR-W | -0.098 (-0.104, -0.092) | 4.5% | 0.369 |
| 3 | RAR-W | +0.220 (+0.206, +0.234) | 91.5% | 1.000 |
| 3 | CLR-W | -0.036 (-0.042, -0.030) | 29.5% | 0.970 |
| 4 | RAR-W | -0.005 (-0.007, -0.004) | 36.5% | 0.989 |
| 4 | CLR-W | +0.085 (+0.080, +0.090) | 96.8% | 1.000 |
| 5 | RAR-W | -0.013 (-0.015, -0.011) | 21.2% | 0.908 |
| 5 | CLR-W | +0.100 (+0.093, +0.106) | 93.5% | 1.000 |
| 6 | RAR-W | -0.045 (-0.049, -0.041) | 12.5% | 0.737 |
| 6 | CLR-W | -0.009 (-0.012, -0.007) | 35.2% | 0.987 |
| 7 | RAR-W | -0.101 (-0.104, -0.098) | 0.0% | 0.000 |
| 7 | CLR-W | -0.014 (-0.017, -0.012) | 32.0% | 0.979 |

Negative control, no truly differential taxon (200 tables each; every discovery is false):

| depth ratio (g1/g2) | zero fraction g1 / g2 | method | mean false discoveries per table | tables with any false discovery |
|---|---|---|---|---|
| 1 | 0.205 / 0.202 | TSS-W | 0.390 | 1.5% |
| 1 | 0.205 / 0.202 | RAR-W | 0.220 | 1.5% |
| 1 | 0.205 / 0.202 | CLR-W | 0.025 | 2.5% |
| 10 | 0.202 / 0.611 | TSS-W | 55.740 | 99.5% |
| 10 | 0.202 / 0.611 | RAR-W | 0.015 | 1.5% |
| 10 | 0.202 / 0.611 | CLR-W | 99.770 | 100.0% |

## Reading

1. The best method by F1 is TSS-W in 4 cells, CLR-W in 3 and RAR-W in 1. CLR-W is significantly better than the baseline in cells [0, 4, 5] and significantly worse in cells [1, 2, 3, 6, 7].
2. A challenger that is worse on average still wins on many single seeds, so a fixed seed chosen after the fact is not evidence.
3. The raw-power winner has a detected FDR violation in cells [2, 3, 4, 5, 6, 7]. In the load-shift cells [4, 5, 6, 7] no method controls FDR, yet F1 still ranks one above another.
4. With equal depth and no signal, all methods stay within the 5% Benjamini-Hochberg bound, so the inflation in the other cells comes from the generator settings and not from a broken test pipeline.
