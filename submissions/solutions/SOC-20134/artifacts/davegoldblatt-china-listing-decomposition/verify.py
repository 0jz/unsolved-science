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


print("2001 to 2003 listing growth (%):",round(float(100*(value("CHN",2003,"listings")/value("CHN",2001,"listings")-1)),3))
for a,b in [(2003,2005),(2005,2007),(2003,2007)]:
 cap=value('CHN',b,'cap')/value('CHN',a,'cap');count=value('CHN',b,'listings')/value('CHN',a,'listings')
 average=cap/count
 assert abs(math.log(cap)-math.log(count)-math.log(average))<1e-12
 print(a,b,'nominal USD cap multiple / listing multiple / average-cap multiple:',*[round(float(x),4) for x in (cap,count,average)])
