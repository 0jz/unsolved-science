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


a,b=(panel['RUS',y] for y in (2001,2005))
s=b['credit']/a['credit'];g=b['real']/a['real'];infl=(b['nominal']/b['real'])/(a['nominal']/a['real'])
total=(b['nominal']*b['credit'])/(a['nominal']*a['credit'])
assert total==s*g*infl
print('2001 and 2005 bank credit/GDP (%):',round(float(a['credit']),3),round(float(b['credit']),3))
print('Depth, real GDP, deflator factors:',*[round(float(x),4) for x in (s,g,infl)])
print('Nominal / GDP-deflated implied credit growth factors:',round(float(total),4),round(float(s*g),4))
