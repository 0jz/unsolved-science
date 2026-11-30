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


p,q=(panel['SSF',y] for y in [2000,2019])
a,b=p['rate']/100,q['rate']/100; s,t=p['pop'],q['pop']
assert b<a and t/s>a/b and t*b>s*a
print('Population factor / break-even:',round(float(t/s),4),round(float(a/b),4))
print('Count proxy in millions:',round(float(s*a/10**6),2),round(float(t*b/10**6),2))
print('2019 count proxy at 2000 population:',round(float(s*b/10**6),2),'million')
