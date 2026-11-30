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


scores=[];opposite=[]
for year in range(2015,2023):
    rows=[panel[c,year] for c in ('BEL','NLD','IRL','LUX')]
    net=sum(r['flow'] for r in rows);absnet=sum(abs(r['flow']) for r in rows);gdp=sum(r['gdp'] for r in rows)
    rate=100*net/gdp;equal=sum(r['share'] for r in rows)/4
    assert abs(rate-sum(r['share']*r['gdp'] for r in rows)/gdp)<F('0.02')
    scores.append((1-abs(net)/absnet,year));opposite.extend([year] if rate*equal<0 else [])
score,y=max(scores)
print('Highest observed cancellation:',y,f'{float(100*score):.3f}%')
print('Opposite signs for equal-country vs pooled rates:',opposite)
assert 0<score<=1
