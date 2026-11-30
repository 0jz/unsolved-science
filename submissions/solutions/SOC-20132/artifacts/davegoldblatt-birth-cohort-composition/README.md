# Separate birth volume from the sex ratio in China’s newborn male surplus

The Chinese one-child-policy commentary identifies sex composition at birth and subsequent demographic imbalances. This calculation uses a concrete outcome with a fixed cohort year: male births minus female births.

For B births and male/female ratio r, the gap is B(r−1)/(r+1). Estimate B as population times crude birth rate per thousand. Decompose the 2000-to-2023 change by averaging the two possible orders of changing volume and composition. The contributions sum exactly to the change in the calculated gap.

This is a synthetic demographic accounting exercise. Population and birth estimates may use different underlying population benchmarks. The result neither measures marriage prospects nor identifies effects of a policy. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: ratio = SP.POP.BRTH.MF, birthrate = SP.DYN.CBRT.IN, population = SP.POP.TOTL. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Approximate excess male births, 2000 and 2023: 1402838 461840
Change attributable arithmetically to birth volume and ratio: -567371 -373627
```

[Source 1](https://www.bmj.com/rapid-response/2011/10/31/open-problems-chinas-one-child-family-policy-men-surplus-and-support-elder) · [Source 2](https://api.worldbank.org/v2/country/CHN/indicator/SP.POP.BRTH.MF?source=2&date=1990:2023&format=json&per_page=20000) · [Source 3](https://api.worldbank.org/v2/country/CHN/indicator/SP.DYN.CBRT.IN?source=2&date=1990:2023&format=json&per_page=20000) · [Source 4](https://api.worldbank.org/v2/country/CHN/indicator/SP.POP.TOTL?source=2&date=1990:2023&format=json&per_page=20000) · [Source 5](https://openalex.org/W2625673004)
