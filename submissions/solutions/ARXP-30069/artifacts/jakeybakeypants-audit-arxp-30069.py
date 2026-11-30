import random, math, json
# 1D East model on a ring of L sites: site i resampled (Bernoulli(q) -> 1) at rate 1 if site i-1 is 1 (facilitating). Time unit: 1 per site-update attempt per unit time.
def tau(q,L=64,reps=40,tmax=20000,seed=0):
    r=random.Random(seed); C=[];
    ts=[1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
    acc={t:0.0 for t in ts}; n=0
    for _ in range(reps):
        s=[1 if r.random()<q else 0 for _ in range(L)]; s0=s[:]; t=0.0; k=0
        while k<len(ts):
            i=r.randrange(L); t+=1.0/L
            if s[i-1]==1: s[i]=1 if r.random()<q else 0
            while k<len(ts) and t>=ts[k]:
                acc[ts[k]]+=sum((s0[j]-q)*(s[j]-q) for j in range(L))/L/(q*(1-q)); k+=1
        n+=1
    c={t:acc[t]/n for t in ts}
    for t in ts:
        if c[t]<math.exp(-1): return t,c
    return None,c
out={}
for q in (0.5,0.4,0.3,0.25):
    t,c=tau(q,reps=15)
    out['q=%.2f'%q]={'first_grid_time_C_below_1/e':t,'C(t=16)':round(c[16],3),'C(t=256)':round(c[256],3)}
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/ARXP-30069/artifacts/jakeybakeypants-audit-arxp-30069-results.json','w'),indent=1)
