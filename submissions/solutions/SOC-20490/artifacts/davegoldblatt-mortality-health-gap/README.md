# Test the identifiability of healthy life expectancy from Swedish mortality alone

The source proposes estimating historical Swedish healthy life expectancy from life tables and checking against modern HALE. Test whether a mortality table uniquely determines expected time in health as epidemiologically defined. Use published Swedish total period life expectancy as the integral of its survival curve.

For survival S and age-specific expected health weight h among survivors in [0,1], expected healthy years equal the integral of S times h. Hold the entire survival curve fixed. The constant health profiles h=1 and h=4/5 give healthy years LE and 0.8 LE respectively at every age, while every statistic computed from the mortality table remains identical. The attainable range absent morbidity constraints is [0,LE] under constant weights.

The two health profiles are identification controls, not estimates of Swedish morbidity. A validated model can still predict healthy years under additional empirical assumptions. WDI observations do not extend to 1751. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: le = SP.DYN.LE00.IN. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
1960 same LE, healthy years at weights 1 and 0.8: 73.006 58.404 difference 14.601
1990 same LE, healthy years at weights 1 and 0.8: 77.537 62.029 difference 15.507
2020 same LE, healthy years at weights 1 and 0.8: 82.356 65.885 difference 16.471
```

[Source 1](https://api.worldbank.org/v2/country/SWE/indicator/SP.DYN.LE00.IN?source=2&date=1960:2023&format=json&per_page=20000) · [Source 2](https://doi.org/10.31235/osf.io/akf8v)
