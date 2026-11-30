# Contrast accounts, ATMs and bank branches in Mexico on shared survey years

Del Angel documents growth of cashless payment instruments alongside continued cash use in Mexico. WDI supplies Findex survey years for ownership and annual financial access measures. ATMs can facilitate cash withdrawals even for account owners.

At years with an actual account-ownership observation, divide ATMs per 100,000 adults by commercial-bank branches per 100,000 adults. The common adult scaling cancels. Report both infrastructure rates, their ratio and the account share. Preserve the missing survey years rather than interpolating annual ownership data.

The two facility counts come from different facility categories. The ratio is an infrastructure comparison. It cannot identify how many account holders use cash or how much cash they spend. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: atm = FB.ATM.TOTL.P5, branches = FB.CBK.BRCH.P5, account = FX.OWN.TOTL.ZS. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2011 accounts %, ATMs and branches per 100k, ATMs/branch 27.429 45.225 14.531 3.112
2014 accounts %, ATMs and branches per 100k, ATMs/branch 39.141 50.931 14.866 3.426
2017 accounts %, ATMs and branches per 100k, ATMs/branch 36.042 56.416 14.233 3.964
2022 accounts %, ATMs and branches per 100k, ATMs/branch 48.971 66.461 12.382 5.368
```

[Source 1](https://hoover-s3-website.s3.us-west-2.amazonaws.com/s3fs-public/research/docs/16108_-_cashless_payments_and_the_persistence_of_cash_-_del_angel_0.pdf) · [Source 2](https://api.worldbank.org/v2/country/MEX/indicator/FB.ATM.TOTL.P5?source=2&date=2011:2022&format=json&per_page=20000) · [Source 3](https://api.worldbank.org/v2/country/MEX/indicator/FB.CBK.BRCH.P5?source=2&date=2011:2022&format=json&per_page=20000) · [Source 4](https://api.worldbank.org/v2/country/MEX/indicator/FX.OWN.TOTL.ZS?source=2&date=2011:2022&format=json&per_page=20000) · [Source 5](https://openalex.org/W2462176637)
