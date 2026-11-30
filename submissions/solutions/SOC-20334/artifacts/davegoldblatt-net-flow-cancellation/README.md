# How much cancellation is hidden in a four-economy net FDI aggregate?

The World Investment Report addresses international investment. In Belgium, Ireland, Luxembourg and the Netherlands net inward FDI can have either sign. Define a fixed four-economy group and calculate results for 2015–2022.

For country net flows f, 1−|sum f|/sum |f| measures cancellation between the positive and negative national totals. For the group’s net-to-GDP rate divide the pooled dollar flows by pooled current-dollar GDP. An equal-country mean answers a different question. Check the GDP-weighted reconstruction against the separately published rates.

The sum of absolute national net positions still excludes gross transactions that cancel inside each country. The selected group is a stress test of aggregation, not a global estimate or a reproduction of a specific UNCTAD table. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: flow = BX.KLT.DINV.CD.WD, share = BX.KLT.DINV.WD.GD.ZS, gdp = NY.GDP.MKTP.CD. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Highest observed cancellation: 2021 95.874%
Opposite signs for equal-country vs pooled rates: [2017]
```

[Source 1](https://api.worldbank.org/v2/country/BEL;NLD;IRL;LUX/indicator/BX.KLT.DINV.CD.WD?source=2&date=2015:2022&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/BEL;NLD;IRL;LUX/indicator/BX.KLT.DINV.WD.GD.ZS?source=2&date=2015:2022&format=json&per_page=20000) · [Source 3](https://api.worldbank.org/v2/country/BEL;NLD;IRL;LUX/indicator/NY.GDP.MKTP.CD?source=2&date=2015:2022&format=json&per_page=20000) · [Source 4](https://doi.org/10.46697/001c.17987)
