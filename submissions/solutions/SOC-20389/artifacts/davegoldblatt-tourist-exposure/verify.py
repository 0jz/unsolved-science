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


for c in ('MLT','HRV','ISL','ESP'):
    d=panel[c,2019];p=d['visits']/d['residents']
    print(c,'visits/resident; visitors per 100 residents if 1 or 7 days:',*[round(float(v),3) for v in [p,100*p/365,700*p/365]])
    assert 700*p/365==7*(100*p/365)
