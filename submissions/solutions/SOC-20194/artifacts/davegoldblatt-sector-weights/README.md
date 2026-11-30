# How much the sector mix changes when Turkish supply chains are counted by firm

Bouguerra et al., Table 1, give separate sector counts for 758 managers and 185 responding firms. The two columns describe the same eleven sectors. The industry, automotive and machinery category combines three labels in one row.

Compute total variation between the sector distributions. For any common sector-level outcome in [0,1], the largest possible difference between the two weighted means is half the sum of absolute share differences. The indicator for sectors more heavily represented among managers attains the upper bound.

This bound isolates sector-composition effects on a bounded outcome. The table cannot identify the within-sector effect of unequal firm response counts.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Max sector-weight gap (percentage points): 6.7896
Attaining sectors: industrial, textile, forestry, other-manufacturing, transport, finance
Largest absolute sector shift: industrial
```

[Source 1](https://openaccess.ihu.edu.tr/bitstreams/795e2061-c2cf-4494-9529-404772b6e893/download) · [Source 2](https://doi.org/10.1111/jpim.12692)
