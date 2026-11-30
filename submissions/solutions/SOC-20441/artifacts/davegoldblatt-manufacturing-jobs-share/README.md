# US manufacturing payrolls can rise while their share of employment falls

The technological-change card asks about employment. In the US establishment survey, payroll levels and employment shares answer different questions even when both use the same sector, dates and seasonal adjustment.

From the monthly BLS series compute December 2010 and December 2019 manufacturing payrolls and their shares of total nonfarm payrolls. To hold the starting share fixed in 2019 would require a specific number of manufacturing jobs. Compare that counterfactual with observed payrolls. This distinguishes an absolute recovery from an industry keeping pace with the rest of employment.

BLS counts payroll jobs, not unique workers. These movements alone do not identify automation, offshoring or productivity effects. The archive includes all 120 monthly observations. Pass the two downloaded JSON responses (manufacturing first) to the script to check every input.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Manufacturing jobs (thousands): 11579 to 12760 ; shares %: 8.8504 8.4061
Additional 2019 jobs needed at fixed 2010 share (thousands): 674.4
```

[Source 1](https://api.bls.gov/publicAPI/v2/timeseries/data/CES3000000001?startyear=2010&endyear=2019) · [Source 2](https://api.bls.gov/publicAPI/v2/timeseries/data/CES0000000001?startyear=2010&endyear=2019) · [Source 3](https://doi.org/10.2139/ssrn.1888515)
