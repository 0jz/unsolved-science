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


t,l=3681700,949700
pt,pl=value('TUR',2018,'pop'),value('LBN',2018,'pop')
a=F(t,t+l);tr=t/pt;lr=l/pl;b=tr/(tr+lr)
w=(F(1,2)-b)/(a-b)
assert b<F(1,2)<a and w*a+(1-w)*b==F(1,2)
print('Refugees per 1,000 residents Turkey / Lebanon:',round(float(1000*tr),2),round(float(1000*lr),2))
print('Turkey share under count / rate normalizations:',round(float(a),4),round(float(b),4),'weight on counts at tie:',round(float(w),4))
