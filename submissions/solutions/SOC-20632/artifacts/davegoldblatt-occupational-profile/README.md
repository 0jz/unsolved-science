# Which environmental ratings change rank across three occupations?

Tolochek (2022), English Table 1, reports sample mean ratings for civil servants, managers, and engineers on 15 potential influences. The abstract gives their respective counts as 132, 221 and 129.

Rank all 15 conditions in each occupation. For each pair, compare its three signed differences. Record a reversal only when at least one occupation prefers each direction. The two largest cross-occupation ranges, and the largest pooled-versus-equal occupational shift, are computed independently of the ranks.

These are descriptive comparisons of rounded subgroup means. No individual-level rank, standard error or association is inferred.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Reversing pairs out of 105: 15
Two largest ranges: ['Science', 'Fathers']
Largest sample-weight minus equal-weight shift: Science 0.1443
```

[Source 1](https://msupsyj.ru/upload/iblock/a27/1fkobrr5oh9ehuu7p2hxj038jwq065wm/VMU_Ser_14_4_2022_136_158.pdf) · [Source 2](https://doi.org/10.11621/vsp.2022.04.06)
