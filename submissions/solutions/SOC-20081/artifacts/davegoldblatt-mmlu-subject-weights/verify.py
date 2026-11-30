from pathlib import Path
from csv import DictReader
from fractions import Fraction as F
import sys,json
with Path(__file__).with_name('subject-counts.csv').open() as f:
    counts={r['subject']:int(r['test_rows']) for r in DictReader(f)}
if len(sys.argv)==2:
    ds=json.load(open(sys.argv[1]))['size']['splits']
    assert counts=={r['config']:r['num_rows'] for r in ds if r['split']=='test' and r['config']!='all'}
n=sum(counts.values());s=len(counts);assert (n,s)==(14042,57)
positive=[k for k,v in counts.items() if v*s>n]
macro=F(len(positive),s);micro=F(sum(counts[k] for k in positive),n)
tv=sum(abs(F(v,n)-F(1,s)) for v in counts.values())/2
assert micro-macro==tv
print('Overweight subjects:',len(positive),'of',s,'; test items:',n)
print('Attaining micro / macro / difference (pp):',*[round(100*float(x),4) for x in [micro,macro,tv]])
