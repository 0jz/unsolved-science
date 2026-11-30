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


for c in ('AUS','CAN','GBR','JPN'):
    forecast=[];walk=[]
    for y in range(2001,2024):
        actual=math.log(float(value(c,y,'fx')/value(c,y-1,'fx')))
        pred=math.log(float((100+value(c,y-1,'inflation'))/(100+value('USA',y-1,'inflation'))))
        forecast.append(actual-pred);walk.append(actual)
    mae=sum(map(abs,forecast))/sum(map(abs,walk));rmse=math.sqrt(sum(e*e for e in forecast)/sum(e*e for e in walk))
    print(c,'relative MAE, relative RMSE, winning years / 23:',round(mae,4),round(rmse,4),sum(abs(a)<abs(b) for a,b in zip(forecast,walk)))
