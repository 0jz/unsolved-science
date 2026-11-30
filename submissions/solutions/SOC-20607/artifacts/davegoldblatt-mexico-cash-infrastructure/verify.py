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


years=[y for c,y in sorted(panel) if {'atm','branches','account'}<=panel[c,y].keys()]
assert years==[2011,2014,2017,2022]
for y in years:
    d=panel['MEX',y];print(y,'accounts %, ATMs and branches per 100k, ATMs/branch',*[round(float(v),3) for v in [d['account'],d['atm'],d['branches'],d['atm']/d['branches']]])
a,b=panel['MEX',years[0]],panel['MEX',years[-1]]
assert b['account']>a['account'] and b['atm']/b['branches']>a['atm']/a['branches']
