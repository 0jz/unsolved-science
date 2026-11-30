from pathlib import Path
from csv import DictReader
import sys
def evaluate(path):
    import math,re,tarfile
    from collections import Counter,defaultdict
    with tarfile.open(path,'r:gz') as f:
        def records(name):
            text=f.extractfile(name).read().decode('latin1').replace('\r','')
            return [(int(k),v) for k,v in re.findall(r'^\.I (\d+)\n(.*?)(?=^\.I |\Z)',text,re.M|re.S)]
        docs=records('cran.all.1400'); queries=records('cran.qry')
        judgments=defaultdict(dict)
        for line in f.extractfile('cranqrel').read().decode().splitlines():
            q,d,grade=map(int,line.split())
            judgments[q][d]=grade
    assert len(queries)==225 and len(docs)==1400 and set(judgments)==set(range(1,226))
    def tokens(text):
        fields=re.findall(r'^\.([A-Z])\s*\n(.*?)(?=^\.[A-Z]\s*$|\Z)',text,re.S|re.M)
        return set(re.findall('[a-z0-9]+',' '.join(v for tag,v in fields if tag in ('T','W')).lower()))
    vocab={i:tokens(text) for i,text in docs}
    df=Counter(w for ws in vocab.values() for w in ws)
    # Integer inverse-document-frequency scores remove platform-dependent float ties.
    weights={w:round(10**6*math.log((len(vocab)+1)/(n+1))) for w,n in df.items()}
    out=[]
    for qid,(source_id,text) in enumerate(queries,1):
        question=tokens(text);r=judgments[qid]
        scored=[]
        for i,words in vocab.items():
            if r.get(i)==-1:continue
            overlap=question & words
            scored.append((i,len(overlap),sum(weights[w] for w in overlap)))
        result=[]
        for col in (1,2):
            top=sorted(scored,key=lambda row:(-row[col],row[0]))[:10]
            result.extend(sum(1<=r.get(i,0)<=upper for i,_,_ in top) for upper in (2,4))
        out.append([qid,source_id,*result])
    return out

with Path(__file__).with_name('query-hits.csv').open() as f:
    rows=[[int(value) for value in r.values()] for r in DictReader(f)]
assert len(rows)==225
if len(sys.argv)==2:assert rows==evaluate(sys.argv[1])
assert all(lo<=broad and hi<=whole for _,_,lo,broad,hi,whole in rows)
print('Mean precision@10 for overlap(strict,broad), IDF(strict,broad):',*[round(sum(r[j] for r in rows)/2250,5) for j in range(2,6)])
flip=[r[0] for r in rows if (r[4]-r[2])*(r[5]-r[3])<0]
different_tie=sum(((r[4]==r[2]) != (r[5]==r[3])) for r in rows)
print('Strict winner reversals:',len(flip),'; queries changing between tie and strict ordering:',different_tie)
assert not flip and different_tie==67
