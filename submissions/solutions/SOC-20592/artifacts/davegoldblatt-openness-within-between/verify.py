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


countries=sorted({c for c,y in panel});years=range(2000,2020)
x={(c,y):float(value(c,y,'trade')) for c in countries for y in years}
z={(c,y):math.log(float(value(c,y,'income'))) for c in countries for y in years}
def decompose(v):
    cm={c:statistics.mean(v[c,y] for y in years) for c in countries}
    w={(c,y):v[c,y]-cm[c] for c,y in v}
    ym={y:statistics.mean(w[c,y] for c in countries) for y in years}
    return [cm[c] for c in countries],[w[k] for k in sorted(v)],[w[k]-ym[k[1]] for k in sorted(v)]
assert len(x)==160
print('Between, within, within after year demeaning:',*[round(statistics.correlation(a,b),5) for a,b in zip(decompose(x),decompose(z))])
