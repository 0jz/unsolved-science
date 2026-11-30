# Separate local water coverage from population composition in Uruguay

The study examines water management following Uruguay’s restatization. Test one measurable outcome, access to at least basic drinking water, over 2004–2019. It measures access to a service rather than price, public participation or water quality.

Construct a national rate as the population-weighted mean of urban and rural access. An exact symmetric change decomposition uses the average urban share for urban improvement, the average rural share for rural improvement, and the average urban-rural gap for the composition change. Compare the reconstructed and directly reported national rates at both endpoints.

The population shares and JMP coverage series may come from different revisions. All results are descriptive, and the before/after interval has no untreated comparator. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: urban = SH.H2O.BASW.UR.ZS, rural = SH.H2O.BASW.RU.ZS, weight = SP.URB.TOTL.IN.ZS, reported = SH.H2O.BASW.ZS. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Urban, rural, composition contributions (pp): 0.789 1.2345 0.4839
Reconstructed minus published 2004, 2019 (pp): -0.2915 -0.0035
```

[Source 1](https://api.worldbank.org/v2/country/URY/indicator/SH.H2O.BASW.UR.ZS?source=2&date=2000:2023&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/URY/indicator/SH.H2O.BASW.RU.ZS?source=2&date=2000:2023&format=json&per_page=20000) · [Source 3](https://api.worldbank.org/v2/country/URY/indicator/SP.URB.TOTL.IN.ZS?source=2&date=2000:2023&format=json&per_page=20000) · [Source 4](https://api.worldbank.org/v2/country/URY/indicator/SH.H2O.BASW.ZS?source=2&date=2000:2023&format=json&per_page=20000) · [Source 5](https://doi.org/10.1016/j.jup.2021.101273)
