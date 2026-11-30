# How often does size weighting reverse the high-dividend versus zero-dividend return ranking?

French’s dividend-yield portfolios form each June and report both value- and equal-weighted returns. Use the top 30% of positive-yield stocks and the zero-dividend group. The benchmark focuses on 1980–2024, a fixed 45-year window.

Compound the 12 monthly portfolio returns separately in each group and weighting scheme. For each calendar year subtract the zero-dividend portfolio return from the high-dividend portfolio return. A strict sign reversal between weighting schemes establishes that even the direction of that year’s ex-post payoff contrast depends on its investment weights.

Portfolio membership can change at June reconstitution. These are historical total returns to sorted portfolios, not estimates of the causal effect of paying dividends or a tax preference. Monthly percentage returns come from Kenneth French’s data library (CRSP 202609 release). The input ZIP SHA-256 is 427c4f967135bf2a411cde0a630b6360274691daed908d720c1d729dd7638cb9. To compare every included return against that vintage, pass the downloaded ZIP path to verify.py.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Opposite annual rankings: 10 of 45; years: [1990, 1995, 1998, 2004, 2005, 2015, 2018, 2019, 2023, 2024]
Mean annual high-minus-zero spread (percentage points), value / equal: -0.274 2.507
```

[Source 1](https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/Portfolios_Formed_on_D-P_CSV.zip) · [Source 2](https://github.com/Okidoki9903/unsolved-science/pull/135) · [Source 3](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_economics#Financial_economics)
