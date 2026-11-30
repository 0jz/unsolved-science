import random, json, statistics, collections
# Two-queue polling DES: Q1 gated, Q2 1-limited, Poisson arrivals, Exp(1) service, deterministic switchover s.
def sim(seed,l1,l2,s,T):
    r=random.Random(seed); arr=[[],[]]
    for q,l in enumerate((l1,l2)):
        t=0
        while True:
            t+=r.expovariate(l)
            if t>T: break
            arr[q].append(t)
    idx=[0,0]; Q=[collections.deque(),collections.deque()]; now=0; W=[[],[]]; q=0
    def admit(upto):
        for k in (0,1):
            while idx[k]<len(arr[k]) and arr[k][idx[k]]<=upto: Q[k].append(arr[k][idx[k]]); idx[k]+=1
    while now<T:
        admit(now)
        if q==0:
            n=len(Q[0])  # gated: serve those present at polling instant
            for _ in range(n):
                a=Q[0].popleft(); W[0].append(now-a); now+=r.expovariate(1.0); admit(now)
        else:
            if Q[1]:
                a=Q[1].popleft(); W[1].append(now-a); now+=r.expovariate(1.0)
        now+=s; q=1-q
    return [statistics.mean(w[len(w)//10:]) for w in W]
out={'params':{'lambda1':0.3,'lambda2':0.3,'switch':0.1,'T':100000}}
res=[sim(sd,0.3,0.3,0.1,100000) for sd in range(5)]
for i in (0,1):
    v=[x[i] for x in res]
    out['mean_wait_Q%d'%(i+1)]={'mean':round(statistics.mean(v),4),'sd_over_5_seeds':round(statistics.stdev(v),4)}
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/ARXC-30016/artifacts/jakeybakeypants-audit-arxc-30016-results.json','w'),indent=1)
