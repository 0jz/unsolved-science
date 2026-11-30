# Convert international tourist arrivals into an explicit resident exposure scenario

The tourism specialty challenge focuses on residents’ quality of life. Annual inbound visits per resident supply one measurable exposure, while the average daily number of visitors requires time spent in the destination.

Divide reported 2019 arrivals by resident population. Under a stipulated mean stay of L days per recorded visit, calculate mean visitor-days per resident-day as arrivals×L/(365×residents). Run L=1 and 7. This exposes the sevenfold difference from duration alone on exactly the observed visit totals.

These are scenarios, not estimates of nights. National reporting conventions can count border arrivals or accommodation arrivals differently, and some series include same-day visitors. Residents’ reported experiences, local seasonality and tourists’ unique identities are not measured. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: visits = ST.INT.ARVL, residents = SP.POP.TOTL. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
MLT visits/resident; visitors per 100 residents if 1 or 7 days: 6.983 1.913 13.393
HRV visits/resident; visitors per 100 residents if 1 or 7 days: 15.198 4.164 29.146
ISL visits/resident; visitors per 100 residents if 1 or 7 days: 6.107 1.673 11.712
ESP visits/resident; visitors per 100 residents if 1 or 7 days: 2.678 0.734 5.135
```

[Source 1](https://api.worldbank.org/v2/country/MLT;HRV;ISL;ESP/indicator/ST.INT.ARVL?source=2&date=2000:2019&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/MLT;HRV;ISL;ESP/indicator/SP.POP.TOTL?source=2&date=2000:2019&format=json&per_page=20000) · [Source 3](https://doi.org/10.3389/frsut.2023.1341765)
