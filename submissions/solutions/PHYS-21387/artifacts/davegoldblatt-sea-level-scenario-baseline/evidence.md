# Comparing the scenario endpoints with a historical tide-gauge trend

The Mediterranean coastal review reports a historical global mean tide-gauge trend of 1.7 mm per year. Its discussion of RCP8.5 places the 2100 rise at 1.10 m relative to 1995–2014. Using 2004.5 as the midpoint yields 1100 mm divided by 95.5 years, or 11.52 mm per year. Using 1995 and 2014 instead gives 10.48 and 12.79 mm per year. Those numbers show the sensitivity to representing a reference-period mean by one date.

This is a rate-equivalent of the review’s scenario endpoint. It assumes no particular shape of the future sea-level trajectory and does not estimate the local relative rise at a Mediterranean site, where vertical land motion also contributes.

## Reproduce

Run with Python 3.

```python
historical = 1.7
height_mm = 1100
for base in (1995, (1995+2014)/2, 2014):
    rate = height_mm/(2100-base)
    print(base, "mean mm/yr", round(rate,2), "historical multiple",round(rate/historical,2))
```

Output:

```text
1995 mean mm/yr 10.48 historical multiple 6.16
2004.5 mean mm/yr 11.52 historical multiple 6.78
2014 mean mm/yr 12.79 historical multiple 7.52
```

[The vulnerability of the Mediterranean coastal areas in response to the sea level dynamics: a short review of causes, effects and open questions](https://doi.org/10.4454/4d843k06) · [Coastal review, historical rates and scenario baselines](https://www.gfdq.glaciologia.it/index.php/GFDQ/article/download/1106/1429)
