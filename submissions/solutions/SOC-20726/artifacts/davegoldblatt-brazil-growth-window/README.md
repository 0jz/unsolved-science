# Brazil’s slowdown under moving three-year GDP-per-capita windows

The 2013 paper identifies a Brazilian growth slowdown following a decade of expansion. This comparison pins the timing question to real GDP per capita and contrasts the preceding windows with those ending after publication.

Use constant local-currency GDP per capita to compute the geometric annual growth rate over every three-year window ending 2004 through 2018. Compare 2007–2010, 2010–2013 and 2013–2016, then locate the weakest three-year window in the observed span. This avoids allocating a whole window’s growth to its endpoint.

GDP per capita describes average production. The windows overlap, and the series cannot attribute changes to political institutions or establish effects on global influence. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: percap = NY.GDP.PCAP.KN. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2007 2010 annual real per capita growth (%): 3.185
2010 2013 annual real per capita growth (%): 2.131
2013 2016 annual real per capita growth (%): -2.89
Lowest rolling three-year CAGR: 2013 2016 -2.89
```

[Source 1](https://api.worldbank.org/v2/country/BRA/indicator/NY.GDP.PCAP.KN?source=2&date=2001:2018&format=json&per_page=20000) · [Source 2](https://doi.org/10.1080/23258020.2013.824226)
