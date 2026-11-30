# Testing the Russian education-spending benchmark against the UNESCO/WDI series

The study gives 3.7% of GDP as Russian education financing in 2020. The public WDI indicator compiled from UNESCO measures total government expenditure on education as a share of GDP and permits a denominator-specific cross-check.

Extract the 2020 value and test whether it rounds to 3.7 at one decimal place. Across the 2015–2022 public series, identify the observed year nearest 3.7, retaining missing years as missing. These checks separate a date mismatch from a possible difference in spending scope or vintage.

The source may use a different fiscal universe or statistical vintage. A discrepancy between definitions would not show that financing caused changes in teaching quality. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: gdp_share = SE.XPD.TOTL.GD.ZS. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2020 official-series share; difference from 3.7 percentage points: 4.0164 0.3164
Inside nearest-tenth interval [3.65,3.75): False
Closest available year/value: 2019 3.6956 available years: [2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022]
```

[Source 1](https://api.worldbank.org/v2/country/RUS/indicator/SE.XPD.TOTL.GD.ZS?source=2&date=2015:2022&format=json&per_page=20000) · [Source 2](https://doi.org/10.24891/ni.18.4.631)
