from pathlib import Path
from csv import DictReader
import math,statistics,sys
from fractions import Fraction as F
def extract_sections(source, sections, start, end):
    import csv, io, re
    from zipfile import ZipFile
    with ZipFile(source) as z:
        lines=z.read(z.namelist()[0]).decode('latin1').splitlines()
    out={}
    for label, header, names in sections:
        pos=next(i for i,line in enumerate(lines) if line.strip()==header)+1 if header else 0
        first=next(i for i in range(pos,len(lines)) if lines[i].strip().startswith(','))
        columns=[cell.strip() for cell in next(csv.reader([lines[first]]))]
        indexes=[columns.index(name) for name in names]
        for line in lines[first+1:]:
            cells=next(csv.reader([line]))
            if not cells or not re.fullmatch(r'\d{6}',cells[0].strip()):break
            date=int(cells[0])
            if start<=date<=end:
                r=out.setdefault(date,{})
                for name,j in zip(names,indexes):
                    v=cells[j].strip()
                    if float(v) in (-99.99,-999):raise ValueError('Missing value in chosen sample')
                    r[label+name]=v
    return out

with Path(__file__).with_name('months.csv').open() as f:
    raw={int(r['yyyymm']):{k:v for k,v in r.items() if k!='yyyymm'} for r in DictReader(f)}
if len(sys.argv)==2:
    assert raw == extract_sections(sys.argv[1],[('', None, ['Mkt-RF', 'RF'])],199001,202412)
data={d:{k:float(v)/100 for k,v in r.items()} for d,r in raw.items()}
dates=sorted(data)
assert len(dates)==12*(202412//100-199001//100+1)

ret=[data[d]['RF']+data[d]['Mkt-RF'] for d in dates]
for k in [60,120]:
    hits=0;loss=[]
    for t in range(120,len(ret)):
        prior=sorted(ret[t-k:t]);q=prior[math.ceil(.05*k)-1];err=ret[t]-q
        hits+=err<0;loss.append(err*(.05-(err<0)))
    assert len(loss)==300 and all(v>=0 for v in loss)
    print(k,'months: tail hits',hits,'/ 300; mean pinball loss in percentage points',round(100*statistics.mean(loss),5))
