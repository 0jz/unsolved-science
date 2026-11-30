import json
from pathlib import Path
from decimal import Decimal as D
a=json.loads(Path('eurostat.json').read_text(),parse_float=D)
for dim,label in [('unit','CLV_PCH_PRE'),('s_adj','SCA'),('geo','AT'),('na_item','B1GQ')]: assert list(a['dimension'][dim]['category']['index'])==[label]
index=a['dimension']['time']['category']['index']; rates={k:D(a['value'][str(v)]) for k,v in index.items()}
change=100*((1+rates['2012-Q1']/100)*(1+rates['2012-Q2']/100)-1)
print('2011 Q1 and Q3',rates['2011-Q1'],rates['2011-Q3'])
print('2012 Q1 and Q2',rates['2012-Q1'],rates['2012-Q2'],'percent; two quarters compounded',change)
assert change==D('0.1985')
