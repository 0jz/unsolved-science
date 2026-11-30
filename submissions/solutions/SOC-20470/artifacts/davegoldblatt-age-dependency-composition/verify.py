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


for start,end in [(2000,2010),(2010,2020),(2000,2020)]:
 d=[value('RUS',end,k)-value('RUS',start,k) for k in ('young','older')]
 print(start,end,'change per 100 working-age people (young, older, combined):',*[round(float(x),3) for x in (*d,sum(d))])
for y in (2000,2010,2020):
 o=value('RUS',y,'older'); print(y,'older share of dependent-age population (%):',round(float(100*o/(o+value('RUS',y,'young'))),3))
