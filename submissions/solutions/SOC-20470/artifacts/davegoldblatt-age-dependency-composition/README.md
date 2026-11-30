# Young and old dependency across two decades of Russian family policy

The Russian family-policy article identifies population aging as a central challenge and considers changes over twenty years. The same total age-dependency ratio can combine different demands on working-age adults.

Use separate ratios per 100 people aged 15–64 for those aged under 15 and those aged 65+. Compare 2000, 2010 and 2020; separate the two contributions to each decade’s total change. Then calculate the share of dependent-age people accounted for by older adults.

Age-defined dependency describes population structure. It omits unpaid care, financial transfers and labor-force status and cannot measure whether family policy worked. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: young = SP.POP.DPND.YG, older = SP.POP.DPND.OL. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2000 2010 change per 100 working-age people (young, older, combined): -4.83 -0.093 -4.923
2010 2020 change per 100 working-age people (young, older, combined): 5.392 5.533 10.925
2000 2020 change per 100 working-age people (young, older, combined): 0.562 5.44 6.003
2000 older share of dependent-age population (%): 40.631
2010 older share of dependent-age population (%): 45.568
2020 older share of dependent-age population (%): 46.686
```

[Source 1](https://api.worldbank.org/v2/country/RUS/indicator/SP.POP.DPND.YG?source=2&date=2000:2020&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/RUS/indicator/SP.POP.DPND.OL?source=2&date=2000:2020&format=json&per_page=20000) · [Source 3](https://doi.org/10.17072/2218-9173-2021-1-71-88)
