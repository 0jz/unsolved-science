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
    assert raw == extract_sections(sys.argv[1],[('', 'Average Value Weighted Returns -- Monthly', ['NoDur', 'Durbl', 'Manuf', 'Enrgy', 'HiTec', 'Telcm', 'Shops', 'Hlth', 'Utils', 'Other'])],200001,202412)
data={d:{k:float(v)/100 for k,v in r.items()} for d,r in raw.items()}
dates=sorted(data)
assert len(dates)==12*(202412//100-200001//100+1)

keys=list(data[dates[0]])
joint_d=min(dates,key=lambda d:statistics.mean(data[d].values()))
mins={k:min(dates,key=lambda d:data[d][k]) for k in keys}
joint=statistics.mean(data[joint_d].values());separate=statistics.mean(data[d][k] for k,d in mins.items())
assert separate<joint and len(set(mins.values()))>1
print('Joint minimum:',joint_d,round(joint*100,3),'%; separately minimized:',round(separate*100,3),'%')
print('Distinct dates used:',len(set(mins.values())),'; severity difference:',round(100*(joint-separate),3),'pp')
