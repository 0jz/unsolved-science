# Separating Chinese stock-market growth into listing count and value per listed firm

The 2003 source asks about China’s investment funds and the development of its securities market after WTO entry. Market capitalization is an aggregate part of that setting and can rise with either more domestically listed companies or higher mean market value.

Count listings from the 2001 accession year, then compare capitalization between 2003, 2005 and 2007. WDI supplies listing counts but no capitalization in 2000–2002 for this query. Decompose each change in total listed capitalization into log growth in the number of domestic listings plus log growth in capitalization per listing. This prevents changes in company counts from being classified automatically as valuation changes.

The exchange aggregates exclude unlisted investment funds. The surrounding years give descriptive comparisons; they do not estimate an accession effect. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: cap = CM.MKT.LCAP.CD, listings = CM.MKT.LDOM.NO. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2001 to 2003 listing growth (%): 11.352
2003 2005 nominal USD cap multiple / listing multiple / average-cap multiple: 0.7834 1.0716 0.731
2005 2007 nominal USD cap multiple / listing multiple / average-cap multiple: 11.1456 1.1111 10.031
2003 2007 nominal USD cap multiple / listing multiple / average-cap multiple: 8.7311 1.1907 7.333
```

[Source 1](https://api.worldbank.org/v2/country/CHN/indicator/CM.MKT.LCAP.CD?source=2&date=2000:2007&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/CHN/indicator/CM.MKT.LDOM.NO?source=2&date=2000:2007&format=json&per_page=20000) · [Source 3](https://openalex.org/W2371695145)
