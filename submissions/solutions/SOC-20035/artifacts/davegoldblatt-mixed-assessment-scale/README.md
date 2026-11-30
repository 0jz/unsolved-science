# When the short-answer advantage exceeds the multiple-choice advantage on the raw scale

In the low-achievement subgroup, the physiology study reports OPBI-versus-LI standardized differences 1.865 (short answer) and 1.166 (multiple choice), and OPBI-versus-GPBI values 1.109 and 0.716. The exams give the two formats equal weight.

Write each raw advantage as its reported d times the corresponding pooled SD. The raw short-answer gain exceeds the multiple-choice gain exactly when SD_short/SD_MC exceeds d_MC/d_short for that comparison. Bound the threshold under independent rounding to the printed three decimals. Show an equal-weight composite example on each side.

Equal exam weights do not supply the pooled SDs or within-student correlation. This calculation identifies raw-scale ordering thresholds and cannot infer composite standardized effects or a test of interaction.

Run `python3 verify.py` in this directory. The reproducible output is

```text
lecture short/MC pooled-SD ratio at crossover: 0.625201 rounding envelope: 0.624765 0.625637
SA share of raw composite gain when SD ratio is 0.5 or 1: [0.4444, 0.6153]
guided short/MC pooled-SD ratio at crossover: 0.645627 rounding envelope: 0.644885 0.646369
SA share of raw composite gain when SD ratio is 0.5 or 1: [0.4364, 0.6077]
```

[Source 1](https://pubmed.ncbi.nlm.nih.gov/26628656/) · [Source 2](https://doi.org/10.1152/advan.00082.2015)
