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


out={}
for c in ['ESP','DEU']:
    start=value(c,2001,'credit');end=value(c,2007,'credit');infl=math.prod(1+value(c,y,'cpi')/100 for y in range(2002,2008))-1
    out[c]=end-start,100*infl
    print(c,'credit %GDP at endpoints; change pp, compounded CPI change %:',*[round(float(v),3) for v in [start,end,end-start,100*infl]])
assert out['ESP'][0]>0>out['DEU'][0] and min(out['ESP'][1],out['DEU'][1])>0
