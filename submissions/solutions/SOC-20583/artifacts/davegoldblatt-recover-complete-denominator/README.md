# Recovering the denominator behind the public-transport adjective distribution

Table 3 reports percentages for zero through nine adjectives unrelated to comfort. The caption gives survey N=2,265 and excludes missing values. Ten printed percentages permit recovery of the effective denominator under ordinary unweighted rounding.

For each candidate denominator through 2,265, find integer category counts within half of 0.01 percentage point of the ten published percentages, requiring that counts sum to the denominator. Exactly one candidate passes. Recompute the no-comfort percentage among that group, and the interval for the whole survey when the unrepresented group has unknown outcomes.

The reconstruction assumes unweighted percentages rounded to nearest and exhaustively categorized respondents. It cannot identify the reasons that individual records did not contribute.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Unique denominator and counts in order 0..9: 1859 [1, 52, 91, 144, 152, 227, 410, 343, 253, 186]
Unrepresented from 2265: 406
All-survey no-comfort bounds (%), allowing unknown statuses: [8.212, 26.137]
```

[Source 1](https://infoscience.epfl.ch/bitstreams/acc824d1-c94a-4f52-acf5-f6c3bfb34f61/download) · [Source 2](https://doi.org/10.1016/j.jocm.2013.12.001)
