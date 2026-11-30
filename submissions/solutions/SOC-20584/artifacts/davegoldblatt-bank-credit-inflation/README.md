# Separate pre-crisis credit growth from consumer-price inflation in Spain and Germany

The macroprudential review observes that consumer-price signals can miss financial vulnerabilities. One descriptive stress test contrasts the change in domestic bank credit to private borrowers as a GDP share with cumulative CPI inflation for Spain and Germany before 2008.

Compound annual CPI growth from 2002 through 2007. Subtract the 2001 credit share from the 2007 share to measure credit deepening in percentage points. Print both domestic paths and the Spain-minus-Germany difference. A rise in consumer prices does not by itself identify the direction or size of credit deepening.

These are balance-sheet stocks relative to GDP and consumer-price changes. They cannot identify a policy effect, credit quality or a crisis probability. The panel also retains Irish and US source observations wherever available. The included CSV contains the available WDI observations for the stated selection; blank cells are missing. Column definitions: credit = FD.AST.PRVT.GD.ZS, cpi = FP.CPI.TOTL.ZG. Source update date(s): 2026-11-11. The linked API calls reproduce the vintage if the provider has not revised it.

Run `python3 verify.py` in this directory. The reproducible output is

```text
ESP credit %GDP at endpoints; change pp, compounded CPI change %: 94.939 167.636 72.697 20.351
DEU credit %GDP at endpoints; change pp, compounded CPI change %: 111.24 95.498 -15.742 9.927
```

[Source 1](https://api.worldbank.org/v2/country/IRL;ESP;USA;DEU/indicator/FD.AST.PRVT.GD.ZS?source=2&date=2000:2008&format=json&per_page=20000) · [Source 2](https://api.worldbank.org/v2/country/IRL;ESP;USA;DEU/indicator/FP.CPI.TOTL.ZG?source=2&date=2000:2008&format=json&per_page=20000) · [Source 3](https://doi.org/10.5089/9798400226304.087)
