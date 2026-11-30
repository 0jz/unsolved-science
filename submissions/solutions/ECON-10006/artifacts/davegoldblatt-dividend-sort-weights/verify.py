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
    assert raw == extract_sections(sys.argv[1],[('v:', 'Value Weight Returns -- Monthly', ['<= 0', 'Hi 30']), ('e:', 'Equal Weight Returns -- Monthly', ['<= 0', 'Hi 30'])],198001,202412)
data={d:{k:float(v)/100 for k,v in r.items()} for d,r in raw.items()}
dates=sorted(data)
assert len(dates)==12*(202412//100-198001//100+1)

flips=[];spreads=[[],[]]
for year in range(1980,2025):
    ds=[d for d in dates if d//100==year];assert len(ds)==12
    def annual(k):return math.prod(1+data[d][k] for d in ds)-1
    v,e=[annual(p+'Hi 30')-annual(p+'<= 0') for p in ('v:','e:')]
    spreads[0].append(v);spreads[1].append(e)
    if v*e<0:flips.append(year)
print('Opposite annual rankings:',len(flips),'of 45; years:',flips)
print('Mean annual high-minus-zero spread (percentage points), value / equal:',*[round(100*statistics.mean(a),3) for a in spreads])
assert 0<len(flips)<45
