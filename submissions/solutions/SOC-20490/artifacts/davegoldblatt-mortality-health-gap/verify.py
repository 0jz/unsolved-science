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


for y in (1960,1990,2020):
    le=value('SWE',y,'le');print(y,'same LE, healthy years at weights 1 and 0.8:',round(float(le),3),round(float(le*F(4,5)),3),'difference',round(float(le/5),3))
    assert le*F(4,5)+le/5==le
