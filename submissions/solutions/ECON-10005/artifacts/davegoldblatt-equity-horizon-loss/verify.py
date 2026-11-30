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
    assert raw == extract_sections(sys.argv[1],[('', None, ['Mkt-RF', 'RF'])],192701,202512)
data={d:{k:float(v)/100 for k,v in r.items()} for d,r in raw.items()}
dates=sorted(data)
assert len(dates)==12*(202512//100-192701//100+1)

logs=[math.log1p(data[d]['RF']+data[d]['Mkt-RF'])-math.log1p(data[d]['RF']) for d in dates]
windows=[math.exp(sum(logs[i-119:i+1])) for i in range(119,len(logs))]
worst=min(range(len(windows)),key=windows.__getitem__)
print('Arithmetic premium, 12 times mean monthly excess:',round(1200*statistics.mean(data[d]['Mkt-RF'] for d in dates),3),'%')
print('Ten-year windows ending below bill wealth:',sum(v<1 for v in windows),'of',len(windows))
print('Worst ten-year start, end and equity/bill wealth:',dates[worst],dates[worst+119],round(windows[worst],5))
assert min(windows)<1<max(windows)
