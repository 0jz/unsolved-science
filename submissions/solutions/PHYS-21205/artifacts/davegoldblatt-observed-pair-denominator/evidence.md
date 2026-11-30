# How a bright-member limit constrains galaxy-group comparisons

The review gives the group catalogue’s magnitude limit as Mᵣ=−19.5 and uses its abundance of observed pairs to explain difficulty resolving satellite structure. Consider an illustrative sample matching the rounded 85%: 51 pairs plus six triples contain 102 pair members and 18 triple members. Then 85% of galaxies in these systems belong to pairs, but 51/57, or 89.5%, of the groups are pairs. With three groups of six in place of six triples, the galaxy fraction is unchanged and the group fraction is 94.4%. In addition to the change in denominator, a fainter undetected companion can change a group’s measured richness.

## Reproduce

Run with Python 3.

```python
for groups,richness in ((6,3),(3,6)):
    n_pairs=51
    print("other richness:",richness,"pair galaxy fraction:",102/(102+groups*richness),"pair group fraction:",round(n_pairs/(n_pairs+groups),4))
```

Output:

```text
other richness: 3 pair galaxy fraction: 0.85 pair group fraction: 0.8947
other richness: 6 pair galaxy fraction: 0.85 pair group fraction: 0.9444
```

[What Regulates Galaxy Evolution? Open questions in our understanding of galaxy formation and evolution](https://doi.org/10.1016/j.newar.2014.08.001) · [Full source](https://arxiv.org/pdf/1407.8366)
