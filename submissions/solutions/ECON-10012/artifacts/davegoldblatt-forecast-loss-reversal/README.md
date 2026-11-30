# Exchange-rate forecasts scored against a driftless random walk under two loss functions

Meese and Rogoff make the random walk a demanding benchmark for exchange-rate forecasts. This small diagnostic uses the previous calendar year’s domestic-minus-US inflation and local-currency-per-dollar annual official rates. Country membership and the 2001–2023 target period are fixed.

For each target t, forecast log(E_t/E_{t−1}) by the domestic-minus-US log inflation differential during t−1. Compare against zero change on the same 23 observations per currency. Report relative MAE and RMSE separately, plus year-by-year wins. No exchange rate or CPI for target t enters the prediction.

This is an indexed annual pseudo-out-of-sample check using revised data; a genuine real-time forecast would also require release calendars and archived vintages. It is not an estimate of the resource cost of trading or a general test of macro models. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: fx = PA.NUS.FCRF, inflation = FP.CPI.TOTL.ZG. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
AUS relative MAE, relative RMSE, winning years / 23: 1.0444 1.0441 7
CAN relative MAE, relative RMSE, winning years / 23: 1.0246 1.0237 8
GBR relative MAE, relative RMSE, winning years / 23: 1.0288 1.0304 11
JPN relative MAE, relative RMSE, winning years / 23: 1.1092 1.1082 10
```

[Source 1](https://doi.org/10.1016/0022-1996(83)90017-X) · [Source 2](https://github.com/Okidoki9903/unsolved-science/pull/81) · [Source 3](https://api.worldbank.org/v2/country/AUS;CAN;GBR;JPN;USA/indicator/PA.NUS.FCRF?source=2&date=2000:2023&format=json&per_page=20000) · [Source 4](https://api.worldbank.org/v2/country/AUS;CAN;GBR;JPN;USA/indicator/FP.CPI.TOTL.ZG?source=2&date=2000:2023&format=json&per_page=20000) · [Source 5](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_economics#International_economics)
