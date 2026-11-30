# How the bibliographic-coupling filter can change a theme frequency

The source reports 128 papers in the big-data and business-strategy corpus, followed by a qualitative review of the 116 interconnected papers. Four themes are identified in the connected review.

For any theme counted on the reviewed papers, enumerate the number of positives among the twelve articles left out. Compute both the full-corpus prevalence interval and the minimum reviewed count needed to guarantee a strict majority in the full corpus. Compare the simple-majority decision over each denominator.

This yields sharp bounds from the paper totals without imputing the excluded papers. The four named themes need not form a mutually exclusive partition.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Full-corpus interval width in points: 9.375
Reviewed positives for possible or guaranteed strict majority: 53 65
Reviewed strict majorities without guaranteed full majority: [59, 60, 61, 62, 63, 64]
```

[Source 1](https://doi.org/10.1108/jkm-02-2020-0156)
