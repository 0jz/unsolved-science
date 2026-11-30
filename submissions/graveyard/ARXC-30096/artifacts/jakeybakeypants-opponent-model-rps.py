import random
from collections import Counter, defaultdict
random.seed(0)
T=30000
def beats(a): return (a+1)%3   # action beating a
def opp_seq(t):  # deterministic period-6 pattern R R P P S S (0,0,1,1,2,2)
    return [0,0,1,1,2,2][t%6]
def run(model):
    cnt=Counter(); ctx=defaultdict(Counter); hist=[]; score=0
    for t in range(T):
        if model=='freq': pred=cnt.most_common(1)[0][0] if cnt else 0
        elif model=='ctx2':
            k=tuple(hist[-2:]); c=ctx[k]; pred=c.most_common(1)[0][0] if c else 0
        else: pred=random.randrange(3)
        me=beats(pred); o=opp_seq(t)
        score+= 1 if me==beats(o) else (-1 if o==beats(me) else 0)
        cnt[o]+=1; ctx[tuple(hist[-2:])][o]+=1; hist.append(o)
    return score/T
for m in ['random','freq','ctx2']: print(m,'avg payoff per round: %.4f'%run(m))
