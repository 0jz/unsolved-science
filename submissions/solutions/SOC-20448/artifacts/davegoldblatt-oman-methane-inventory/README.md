# Oman’s 2015 fugitive methane share in two emissions inventories

The source’s sectoral inventory (Table 2 and accompanying discussion) assigns 76.9% of Oman’s 2015 methane emissions to fugitive oil and gas sources. WDI publishes an independently compiled methane series for fugitive energy emissions and for all sources excluding land use.

Recalculate the same-year sector-to-total percentage in WDI, compare it with 76.9%, and repeat for 2010 and 2020. Since numerator and denominator are in Mt CO₂e under the same AR5 convention, their ratio is invariant to the common methane conversion factor.

The fugitive-energy classification and inventory methods may differ from the paper’s oil/gas boundary. The difference measures inventory sensitivity and cannot identify mitigation impacts. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: fugitive = EN.GHG.CH4.FE.MT.CE.AR5, methane = EN.GHG.CH4.MT.CE.AR5. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2010 fugitive methane / total methane (%): 89.45
2015 fugitive methane / total methane (%): 84.696
2020 fugitive methane / total methane (%): 81.742
WDI minus source, 2015 (percentage points): 7.796
```

[Source 1](https://api.worldbank.org/v2/country/OMN/indicator/EN.GHG.CH4.FE.MT.CE.AR5?source=2&date=2010:2020&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/OMN/indicator/EN.GHG.CH4.MT.CE.AR5?source=2&date=2010:2020&format=json&per_page=20000) · [Source 3](https://doi.org/10.1007/s11356-022-22488-w)
