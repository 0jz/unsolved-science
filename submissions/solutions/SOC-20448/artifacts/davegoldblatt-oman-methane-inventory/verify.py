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


for y in (2010,2015,2020):
 f=value('OMN',y,'fugitive');t=value('OMN',y,'methane'); assert 0<=f<=t
 print(y,'fugitive methane / total methane (%):',round(float(100*f/t),3))
x=100*value('OMN',2015,'fugitive')/value('OMN',2015,'methane')
print('WDI minus source, 2015 (percentage points):',round(float(x-F('76.9')),3))
