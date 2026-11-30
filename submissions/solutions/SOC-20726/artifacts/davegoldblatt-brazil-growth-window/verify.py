from pathlib import Path
from csv import DictReader
from decimal import Decimal
from fractions import Fraction as F
from collections import Counter
import math, statistics
with Path(__file__).with_name('observations.csv').open() as f:
    panel = {(r['country'],int(r['year'])):{k:F(v) for k,v in r.items() if k not in ('country','year') and v} for r in DictReader(f)}
def value(country,year,k):
    return panel[country,year][k]


def cagr(y):return 100*((float(value('BRA',y,'percap')/value('BRA',y-3,'percap')))**(1/3)-1)
rates={y:cagr(y) for y in range(2004,2019)}
for y in (2010,2013,2016):print(y-3,y,'annual real per capita growth (%):',round(rates[y],3))
y=min(rates,key=rates.get);print('Lowest rolling three-year CAGR:',y-3,y,round(rates[y],3))
