# Population growth needed to erase a fall in the sub-Saharan African poverty rate

The African poverty special feature discusses absolute poverty measurement. Here the question is whether a lower poverty rate also means fewer people in extreme poverty. Use the Sub-Saharan Africa WDI aggregate and the current $3 per person per day line at 2021 PPP.

The count proxy N h rises if population growth N1/N0 exceeds h0/h1. Compare the actual 2000 and 2019 growth factors, then hold population fixed at its initial value to isolate the part of the endpoint count coming from the change in the rate.

These products combine WDI regional series. Official survey-poverty counts may use different population coverage, vintages and interpolations. The current PPP threshold differs from that used in the original paper. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: rate = SI.POV.DDAY, pop = SP.POP.TOTL. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Population factor / break-even: 1.6723 1.4214
Count proxy in millions: 424.8 499.79
2019 count proxy at 2000 population: 298.86 million
```

[Source 1](https://github.com/Okidoki9903/unsolved-science/pull/43) · [Source 2](https://api.worldbank.org/v2/country/SSF/indicator/SI.POV.DDAY?source=2&date=1990:2023&format=json&per_page=20000) · [Source 3](https://api.worldbank.org/v2/country/SSF/indicator/SP.POP.TOTL?source=2&date=1990:2023&format=json&per_page=20000) · [Source 4](https://doi.org/10.1073/pnas.0708566104)
