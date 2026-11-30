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


rows=[(y,r['gdp_share']) for (c,y),r in sorted(panel.items()) if 'gdp_share' in r]
x=value('RUS',2020,'gdp_share'); nearest=min(rows,key=lambda t:abs(t[1]-F('3.7')))
print('2020 official-series share; difference from 3.7 percentage points:',round(float(x),4),round(float(x-F('3.7')),4))
print('Inside nearest-tenth interval [3.65,3.75):',F('3.65')<=x<F('3.75'))
print('Closest available year/value:',nearest[0],round(float(nearest[1]),4),'available years:',[y for y,v in rows])
