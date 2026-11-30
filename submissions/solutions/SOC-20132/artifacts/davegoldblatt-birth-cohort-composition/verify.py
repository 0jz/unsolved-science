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


def parts(y):
    d=panel['CHN',y];r=d['ratio']
    return d['population']*d['birthrate']/1000,(r-1)/(r+1)
a,x=parts(2000);b,y=parts(2023)
vol=(b-a)*(x+y)/2; composition=(y-x)*(a+b)/2
assert vol+composition==b*y-a*x and vol<0 and composition<0
print('Approximate excess male births, 2000 and 2023:',round(a*x),round(b*y))
print('Change attributable arithmetically to birth volume and ratio:',round(vol),round(composition))
