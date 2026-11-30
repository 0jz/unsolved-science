# Cost of replacing a common historical stress month with separate sector minima

The Austrian National Bank paper examines vulnerability of stress tests to misspecified risk-factor distributions. Use the ten value-weighted US industry return series as observable, jointly dated shocks and equal month-start portfolio weights.

Calculate the smallest average across the ten industries in a single month from 2000–2024. Separately average their individual minima over those same months. The latter is a lower bound because every component is at least its own minimum, but it need not be a jointly observed scenario. Count how many different dates generated the component losses.

This is a replay on stock-industry returns, not a bank solvency or probability model. The separate-minima shock is a legitimate hypothetical scenario only if labeled as such. Monthly percentage returns come from Kenneth French’s data library (CRSP 202609 release). The input ZIP SHA-256 is cee051709825e60cc38f2aff01c2dec52265aa7ea4a1fefa023a2c8114a5166e. To compare every included return against that vintage, pass the downloaded ZIP path to verify.py.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Joint minimum: 200810 -17.526 %; separately minimized: -20.369 %
Distinct dates used: 4 ; severity difference: 2.843 pp
```

[Source 1](https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/10_Industry_Portfolios_CSV.zip) · [Source 2](https://www.oenb.at/dam/jcr%3A17c4b975-1769-4754-b6b4-3a8abe05e7fe/fsr_25_report_special_topics3_tcm16-256589.pdf) · [Source 3](https://openalex.org/W2235739671)
