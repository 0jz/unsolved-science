# Separate nominal expansion, real expansion and financial deepening in Russian bank credit

Steinherr and Klär’s 2005 assessment examines bank lending after the 1998 crisis. Use 2001–2005, a common-coverage interval in the WDI bank-credit series, to distinguish nominal credit from financial depth.

Reconstruct nominal private bank credit as the bank-credit-to-GDP fraction times nominal GDP in domestic currency. Combine the same credit fraction with constant-price GDP to deflate at the implicit GDP deflator. The exact nominal growth factor equals the product of the credit-share growth factor, real output growth factor and implicit GDP-deflator growth factor.

These are implied aggregate levels based on a reported balance-sheet ratio. The GDP deflator is a benchmark price index, not a bank portfolio price measure. This does not measure lending standards or household access. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: credit = FD.AST.PRVT.GD.ZS, nominal = NY.GDP.MKTP.CN, real = NY.GDP.MKTP.KN. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2001 and 2005 bank credit/GDP (%): 16.823 25.918
Depth, real GDP, deflator factors: 1.5406 1.2814 1.8856
Nominal / GDP-deflated implied credit growth factors: 3.7225 1.9742
```

[Source 1](https://www.econstor.eu/bitstream/10419/151001/1/diw_wr_2005-25.pdf) · [Source 2](https://api.worldbank.org/v2/country/RUS/indicator/FD.AST.PRVT.GD.ZS?source=2&date=1997:2006&format=json&per_page=20000) · [Source 3](https://api.worldbank.org/v2/country/RUS/indicator/NY.GDP.MKTP.CN?source=2&date=1997:2006&format=json&per_page=20000) · [Source 4](https://api.worldbank.org/v2/country/RUS/indicator/NY.GDP.MKTP.KN?source=2&date=1997:2006&format=json&per_page=20000) · [Source 5](https://openalex.org/W1531512150)
