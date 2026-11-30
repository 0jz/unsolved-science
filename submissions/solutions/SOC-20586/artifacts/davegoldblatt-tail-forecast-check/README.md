# Walk-forward lower-tail forecasts under two historical estimation windows

The systematic review identifies weak comparative field validation of financial risk methods. Use a fully observable benchmark any more elaborate return-risk forecast can reproduce: lower-tail prediction for monthly US nominal equity market returns from 2000–2024.

For each evaluation month, use only the preceding 60 or 120 returns and the nearest-rank empirical 5% quantile. Compare the fraction strictly below the forecast and the mean asymmetric pinball loss. Two forecasts can have similar coverage but differ in distance from actual losses. Use exactly the same 300 targets for both forecasts.

The monthly returns come from the French market series. The historical forecasts use final-vintage inputs and disregard transaction costs. The test makes no claim about which published big-data model is superior. Monthly percentage returns come from Kenneth French’s data library (CRSP 202609 release). The input ZIP SHA-256 is b03d39e4bb253dda0f14893db3b78e64b40b8d6549a0fc0fd4111dae84c98618. To compare every included return against that vintage, pass the downloaded ZIP path to verify.py.

Run `python3 verify.py` in this directory. The reproducible output is

```text
60 months: tail hits 18 / 300; mean pinball loss in percentage points 0.60143
120 months: tail hits 22 / 300; mean pinball loss in percentage points 0.59547
```

[Source 1](https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/F-F_Research_Data_Factors_CSV.zip) · [Source 2](https://doi.org/10.3389/frai.2025.1658375)
