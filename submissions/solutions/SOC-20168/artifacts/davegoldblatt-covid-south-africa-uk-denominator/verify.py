from fractions import Fraction as F
from pathlib import Path
import json
data=json.loads(Path('source-cells.json').read_text())
a,b=(data[c] for c in ('South Africa','United Kingdom'))
for day in ('9/2/20','9/30/20'):
    percap=F(b[day]['deaths'],b['population'])/F(a[day]['deaths'],a['population'])
    percase=F(b[day]['deaths'],b[day]['cases'])/F(a[day]['deaths'],a[day]['cases'])
    print(day,'resident and reported-case ratios',round(float(percap),4),round(float(percase),4))
    assert (round(float(percap),2),round(float(percase),2))==({'9/2/20':(3.65,7.50),'9/30/20':(3.19,5.23)}[day])
