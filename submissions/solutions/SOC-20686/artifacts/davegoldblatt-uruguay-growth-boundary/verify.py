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


for y in (2017,2018,2019):
    d=panel['URY',y];pop=100*((100+d['gdp'])/(100+d['percap'])-1)
    print(y,'total growth, per-capita growth, implied population growth (%)',*[round(float(v),4) for v in [d['gdp'],d['percap'],pop]])
assert value('URY',2017,'gdp')>value('URY',2018,'gdp')>0>value('URY',2018,'percap')
