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


a,b=(panel['URY',y] for y in (2004,2019));u,v=a['weight']/100,b['weight']/100
def total(r,w):return w*r['urban']+(1-w)*r['rural']
w=(u+v)/2
effects=[w*(b['urban']-a['urban']),(1-w)*(b['rural']-a['rural']),(v-u)*(a['urban']-a['rural']+b['urban']-b['rural'])/2]
assert sum(effects)==total(b,v)-total(a,u)
print('Urban, rural, composition contributions (pp):',*[round(float(c),4) for c in effects])
print('Reconstructed minus published 2004, 2019 (pp):',*[round(float(total(r,w)-r['reported']),4) for r,w in [(a,u),(b,v)]])
