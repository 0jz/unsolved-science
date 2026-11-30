# Enumerating the three-good example resolves a welfare arithmetic discrepancy

Section 6.5 of the fair-division survey gives a two-agent three-good example in Table 5. Agent one values the goods at 1/3−2ε, 1/3+ε, 1/3+ε; agent two values them at 0, 1/2, 1/2. The following paragraph prints an EF1 welfare expression equal to 1/6−ε.

The displayed summands instead add to 7/6−ε. For each listed positive ε, enumerate all eight allocations and check every ordered envy comparison after removal of one item. The maximum unrestricted and EF1 welfare agree with 4/3−2ε and 7/6−ε on these fixtures. Their ratio tends to the paper’s reported limit 8/7 as ε decreases.

The numerical exhaustive tests concern the published instance. They check the arithmetic on the way to the stated lower bound and do not fix the worst-case price of EF1.

Run `python3 verify.py` in this directory. The reproducible output is

```text
epsilon 1/100 optimal 197/150 EF1 optimal 347/300 ratio 394/347
epsilon 1/1000 optimal 1997/1500 EF1 optimal 3497/3000 ratio 3994/3497
epsilon 1/10000 optimal 19997/15000 EF1 optimal 34997/30000 ratio 39994/34997
```

[Source 1](https://arxiv.org/pdf/2208.08782) · [Source 2](https://doi.org/10.1016/j.artint.2023.103965)
