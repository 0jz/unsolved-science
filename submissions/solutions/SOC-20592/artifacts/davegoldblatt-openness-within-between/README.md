# Separate between-country from within-country trade and income correlations

The trade-and-growth review distinguishes trade openness from its causal effects on incomes. Use trade as a share of GDP and log constant-price GDP per capita for eight fixed economies over 2000–2019. The outcome is the income level; annual growth would test a different relationship.

Compute the Pearson correlation among eight country means. Then remove each country’s mean from every observation and recompute a pooled within-country correlation. Finally remove common year means from the within-country observations. Reporting the three correlations locates which variation is present before any claim about trade liberalization.

The economies are a fixed illustrative panel. These comparisons do not identify tariffs, policy shifts, reverse causation or exogenous instruments. The levels, rather than growth rates, can contain trends. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: trade = NE.TRD.GNFS.ZS, income = NY.GDP.PCAP.KD. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Between, within, within after year demeaning: 0.14131 0.44322 0.04455
```

[Source 1](https://api.worldbank.org/v2/country/CAN;GBR;USA;DEU;JPN;KOR;MEX;BRA/indicator/NE.TRD.GNFS.ZS?source=2&date=2000:2019&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/CAN;GBR;USA;DEU;JPN;KOR;MEX;BRA/indicator/NY.GDP.PCAP.KD?source=2&date=2000:2019&format=json&per_page=20000) · [Source 3](https://doi.org/10.1002/jid.2973)
