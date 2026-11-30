# Read the official US (50 states + DC) ACS 1-year person ZIP; pass its path as the first argument.
import csv, sys, zipfile, io
from collections import defaultdict
from pathlib import Path
cols=['AGEP', 'DEAR', 'DPHY', 'ESR']
def bucket(r):
    if not 25<=r['AGEP']<=64:return
    g='both' if r['DEAR']==1 and r['DPHY']==1 else 'hearing' if r['DEAR']==1 else 'ambulatory' if r['DPHY']==1 else 'neither'
    return g+('.working' if r['ESR'] in (1,2) else '.other')
weights=['PWGTP']+['PWGTP'+str(i) for i in range(1,81)]
cells=defaultdict(lambda:[0]*82)
with zipfile.ZipFile(sys.argv[1]) as z:
    for fn in sorted(n for n in z.namelist() if n.lower().endswith('.csv')):
        with z.open(fn) as raw:
            for row in csv.DictReader(io.TextIOWrapper(raw,encoding='utf-8-sig',newline='')):
                val={k:(int(row[k]) if row[k].strip() else None) for k in cols}
                b=bucket(val)
                if b is None:continue
                v=cells[b];v[0]+=1
                for j,k in enumerate(weights,1):v[j]+=int(row[k])
with Path(__file__).with_name('cells.csv').open() as stream:
    actual={r['bucket']:[int(r['unweighted'])]+[int(r[k]) for k in weights] for r in csv.DictReader(stream)}
assert dict(cells)==actual
print('Reproduced all raw counts and 81 survey-weight totals for each cell.')
