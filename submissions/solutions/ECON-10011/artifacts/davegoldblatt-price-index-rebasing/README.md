# How large are bilateral relative-PPP deviations after five years?

The purchasing-power-parity puzzle concerns the magnitude and persistence of real exchange-rate deviations. Use annual official local-currency-per-dollar exchange rates and national CPIs. The benchmark gives a distribution of observed deviations over an explicit horizon.

For each country let q=E×US_CPI/local_CPI. Compute |log(q[t]/q[t−5])| across fixed five-year windows ending in 2000–2023. Check explicitly that rebasing the two CPI series to arbitrary positive levels leaves every log change invariant. This supplies a unit-independent scale and compares a typically lower-volatility dollar neighbor with two other floating rates.

Official annual exchange rates and annual price indexes represent different baskets and within-year averaging. These overlapping intervals do not identify an adjustment half-life and do not test absolute price-level equality. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: fx = PA.NUS.FCRF, cpi = FP.CPI.TOTL. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
CAN median absolute five-year log deviation, maximum, ending year: 13.172 34.624 2007
GBR median absolute five-year log deviation, maximum, ending year: 12.111 25.2 2019
JPN median absolute five-year log deviation, maximum, ending year: 15.993 37.536 2023
```

[Source 1](https://rogoff.scholars.harvard.edu/publications/purchasing-power-parity-puzzle) · [Source 2](https://github.com/Okidoki9903/unsolved-science/pull/78) · [Source 3](https://api.worldbank.org/v2/country/CAN;GBR;JPN;USA/indicator/PA.NUS.FCRF?source=2&date=1995:2023&format=json&per_page=20000) · [Source 4](https://api.worldbank.org/v2/country/CAN;GBR;JPN;USA/indicator/FP.CPI.TOTL?source=2&date=1995:2023&format=json&per_page=20000) · [Source 5](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_economics#International_economics)
