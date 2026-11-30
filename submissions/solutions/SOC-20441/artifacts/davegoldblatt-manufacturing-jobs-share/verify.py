from pathlib import Path
from fractions import Fraction as F
from csv import DictReader
import sys,json
def read_series(path):
    source=json.loads(Path(path).read_text()); assert source['status']=='REQUEST_SUCCEEDED'
    return {r['year']+'-'+r['period'][1:]:int(r['value']) for r in source['Results']['series'][0]['data'] if r['period']!='M13'}

with Path(__file__).with_name('payrolls.csv').open() as f:
    data={r['month']:(int(r['manufacturing_k']),int(r['total_nonfarm_k'])) for r in DictReader(f)}
if len(sys.argv)==3:
    a,b=map(read_series,sys.argv[1:])
    assert data=={k:(a[k],b[k]) for k in a}
m,t=data['2010-12'];k,u=data['2019-12'];assert k>m and F(k,u)<F(m,t)
print('Manufacturing jobs (thousands):',m,'to',k,'; shares %:',round(100*m/t,4),round(100*k/u,4))
print('Additional 2019 jobs needed at fixed 2010 share (thousands):',round(float(F(m*u,t)-k),2))
