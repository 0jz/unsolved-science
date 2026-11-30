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


for c in ('CAN','GBR','JPN'):
    def q(y,k=1):
        return k*value(c,y,'fx')*value('USA',y,'cpi')/value(c,y,'cpi')
    changes=[]
    for y in range(2000,2024):
        ratio=q(y)/q(y-5); assert ratio==q(y,F(37,13))/q(y-5,F(37,13))
        changes.append((abs(100*math.log(float(ratio))),y))
    peak,year=max(changes)
    print(c,'median absolute five-year log deviation, maximum, ending year:',round(statistics.median(x for x,_ in changes),3),round(peak,3),year)
