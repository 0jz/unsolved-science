# Patent success is not recoverable as the ratio of the two published medians

Table 2 reports patent application and grant medians in NAICS 31, 32, 33 and their pooled sample. Its final column is the mean of firm-level grant-to-application ratios. The secondary NAICS code is 54 in each row.

Compare the median ratio with the reported mean success per row, preserving numerator and denominator order. Rank the three industries under both definitions. A two-firm example separately illustrates why summing grants and applications also changes the estimand.

This checks the published statistic’s interpretation. Per-firm distributions and application-weighted success in the actual sample cannot be reconstructed from the displayed medians.

Run `python3 verify.py` in this directory. The reproducible output is

```text
31 ratio of medians minus mean firm success (pp): -1.573
32 ratio of medians minus mean firm success (pp): -6.424
33 ratio of medians minus mean firm success (pp): -2.512
all ratio of medians minus mean firm success (pp): -3.46
Industry ranks by ratios and mean firm success: ['31', '33', '32'] ['31', '33', '32']
```

[Source 1](https://centaur.reading.ac.uk/110557/1/J%20of%20Product%20Innov%20Manag%20-%202023%20-%20Liu%20-%20Setting%20contextual%20conditions%20to%20resolve%20grand%20challenges%20through%20responsible.pdf) · [Source 2](https://doi.org/10.1111/jpim.12659)
