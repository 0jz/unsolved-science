import random, json, statistics
# Tabular Q-learning on a sparse-reward chain (length 12, goal reward 1 at right end, step cost 0, max 40 steps). Actions: left/right.
L=12;H=40
def run(seed,eps=0.1,eps_ep=12):
    r=random.Random(seed);Q=[[0.0,0.0] for _ in range(L)]
    def ep(learn):
        s=0;g=0
        for t in range(H):
            a=r.randrange(2) if (learn and r.random()<eps) else (0 if Q[s][0]>Q[s][1] else 1 if Q[s][1]>Q[s][0] else r.randrange(2))
            n=min(L-1,max(0,s+(1 if a else -1)));rew=1.0 if n==L-1 else 0.0
            if learn: Q[s][a]+=0.5*(rew+0.95*max(Q[n])*(n!=L-1)-Q[s][a])
            s=n
            if rew: return 1.0
        return 0.0
    for _ in range(eps_ep): ep(True)
    return statistics.mean(ep(False) for _ in range(50))
res=[run(s) for s in range(30)]
out={'chain_len':L,'episodes':12,'seeds':30,'eval_success_mean':round(statistics.mean(res),3),'eval_success_sd':round(statistics.stdev(res),3),'best_seed':max(res),'worst_seed':min(res),'frac_seeds_solved_(>=0.9)':round(sum(x>=0.9 for x in res)/30,3)}
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/ARXC-30078/artifacts/jakeybakeypants-audit-arxc-30078-results.json','w'),indent=1)
