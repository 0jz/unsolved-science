# When two ways to weight host-country exposure give opposite priorities

The refugee-and-conflict card motivates how host exposure is measured. The UNHCR Global Trends 2018 report gives approximately 3,681,700 refugees in Turkey and 949,700 in Lebanon at end-year. These are refugees under UNHCR’s mandate. Use the annual WDI population series for the same countries.

Within this two-country comparison, normalize each country’s count by the two-country total. Separately calculate refugees per resident then normalize those two rates to sum to one. Mix the two resulting Turkey shares with weight w on the count-based allocation. Solve for w at which Turkey and Lebanon tie. Print per-1,000 estimates and verify the endpoint reversal.

The two normalized indices are defined here for a sensitivity test. This does not measure fiscal costs, vulnerability or a preferred aid allocation. Population vintages differ from the UNHCR report; the numerator excludes refugees under the separate UNRWA mandate. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: pop = SP.POP.TOTL. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Refugees per 1,000 residents Turkey / Lebanon: 45.23 158.7
Turkey share under count / rate normalizations: 0.7949 0.2218 weight on counts at tie: 0.4854
```

[Source 1](https://www.unhcr.org/wp-content/uploads/sites/27/2019/06/2019-06-07-Global-Trends-2018.pdf) · [Source 2](https://api.worldbank.org/v2/country/TUR;LBN/indicator/SP.POP.TOTL?source=2&date=2018:2018&format=json&per_page=20000) · [Source 3](https://doi.org/10.3389/fhumd.2019.00001)
