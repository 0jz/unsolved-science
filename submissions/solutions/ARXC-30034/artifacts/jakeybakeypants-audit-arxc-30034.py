import random, math, json, collections
random.seed(11)
# Synthetic (NOT real browser data) fingerprint population: independent Zipf attributes.
def zipf(k,s): 
    w=[1/(i+1)**s for i in range(k)]; t=sum(w); return [x/t for x in w]
ATTR=[('ua',200,1.1),('screen',60,1.2),('fonts',500,1.0),('timezone',30,1.3),('lang',40,1.4),('canvas',300,1.0)]
N=100000
dist={n:zipf(k,s) for n,k,s in ATTR}
pop=[tuple(random.choices(range(k),dist[n])[0] for n,k,s in ATTR) for _ in range(N)]
def stats(cols):
    c=collections.Counter(tuple(p[i] for i in cols) for p in pop)
    H=-sum(v/N*math.log2(v/N) for v in c.values())
    uniq=sum(1 for v in c.values() if v==1)/N
    return round(H,2),round(uniq,4)
out={'population':N,'synthetic':True}
for m in range(1,len(ATTR)+1):
    out['top%d_attrs'%m]={'entropy_bits':stats(list(range(m)))[0],'unique_fraction':stats(list(range(m)))[1]}
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/ARXC-30034/artifacts/jakeybakeypants-audit-arxc-30034-results.json','w'),indent=1)
