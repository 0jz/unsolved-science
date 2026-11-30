# Distinguish study prevalence from the share of aim codes in the loneliness scoping review

Courts et al. report six aim categories across the full corpus with counts 235, 179, 56, 60, 32 and 27. Their review subsequently restricts the methods analysis to 172 primary-focus items. Keep all three denominators distinct.

Let h of 366 items have multiple distinct aim labels. The other items carry at most one each. The h items carry at most sum min(h,cᵢ) labels for the six category counts cᵢ. Test when this upper bound reaches 589. The first possible h is 55. For sharpness, give the first four most frequent labels to 55 rows, omit one label in one row, then place all occurrences of the two smallest categories among those 55 rows. Assign the remaining 311 labels to distinct singleton rows.

The item-prevalence and multi-aim results require no repeated occurrences of the same aim within an item. Without this coding assumption, 235/589 remains the directly identified fraction of aim assignments. The construction is an extremal example, not a reconstruction of original study labels.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Code share, conditional item share (%): 39.898 64.208
Sharp minimum multi-aim items: 55
```

[Source 1](https://academic.oup.com/bjsw/article/54/2/817/7515032) · [Source 2](https://doi.org/10.1093/bjsw/bcad272)
