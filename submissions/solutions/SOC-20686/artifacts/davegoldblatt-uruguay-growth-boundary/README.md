# Test whether Uruguay’s 2018 positive growth extended to output per resident

The country review describes 2018 growth as positive and slower than the prior year. This replay checks the aggregate claim and tests whether it extends to residents. It uses revised WDI national accounts rather than the report’s contemporary data vintage.

Calculate the population-growth factor implied by the ratio of aggregate to per-capita real-output growth factors. Positive aggregate growth can be insufficient to keep per-capita output constant. Contrast 2017–2019 on both measures, including the sign at full precision.

The small per-capita decline is sensitive to data revisions. Real GDP per capita gives an average production measure; it cannot establish household welfare or the distribution of income. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: gdp = NY.GDP.MKTP.KD.ZG, percap = NY.GDP.PCAP.KD.ZG. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2017 total growth, per-capita growth, implied population growth (%) 1.7404 1.4655 0.2709
2018 total growth, per-capita growth, implied population growth (%) 0.1648 -0.0151 0.1799
2019 total growth, per-capita growth, implied population growth (%) 0.9284 0.849 0.0787
```

[Source 1](https://api.worldbank.org/v2/country/URY/indicator/NY.GDP.MKTP.KD.ZG?source=2&date=2000:2023&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/URY/indicator/NY.GDP.PCAP.KD.ZG?source=2&date=2000:2023&format=json&per_page=20000) · [Source 3](https://doi.org/10.4067/s0718-090x2019000200367)
