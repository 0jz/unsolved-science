"""Independent finite-path verification of the replay law and the current bound."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import exp, log


def paths(length,accuracy):
    """A noisy binary controller and a thermal step on a three-site ring."""
    records=[(0,(),(),F(1),F(1))]
    replay_actions={}
    causal_information=0.0
    for _ in range(length):
        history_mass=defaultdict(F); decision_mass=defaultdict(F)
        for x,actions,steps,prob,_ in records:
            history_mass[actions]+=prob
            for a in (0,1):
                pi=accuracy if a==int(x==0) else 1-accuracy
                decision_mass[actions,a]+=prob*pi
        for (past,a),mass in decision_mass.items():
            replay_actions[past,a]=mass/history_mass[past]
        expanded=[]
        for x,actions,steps,prob,q in records:
            for a in (0,1):
                pi=accuracy if a==int(x==0) else 1-accuracy
                bar=replay_actions[actions,a]
                causal_information+=float(prob*pi)*log(float(pi/bar))
                right=F(1,2) if not a else (F(3,4) if x==0 else F(1,4))
                for step,transition in ((1,right),(-1,1-right)):
                    expanded.append(((x+step)%3,actions+(a,),steps+(step,),prob*pi*transition,q*bar*transition))
        records=expanded
    return records,causal_information,replay_actions


def open_mgf(schedule,tilt):
    law={(0,0):F(1)}
    for a in schedule:
        following=defaultdict(F)
        for (x,displacement),mass in law.items():
            right=F(1,2) if not a else (F(3,4) if x==0 else F(1,4))
            for step,p in ((1,right),(-1,1-right)):
                following[( (x+step)%3,displacement+step )]+=mass*p
        law=following
    return sum(float(p)*exp(tilt*y) for (_,y),p in law.items())


def run():
    checked=0
    for length in range(1,5):
        for accuracy in (F(1,2),F(2,3),F(4,5)):
            records,info,actions=paths(length,accuracy)
            assert sum(r[3] for r in records)==sum(r[4] for r in records)==1
            mean=sum(sum(steps)*p for _,_,steps,p,_ in records)
            kl=0.; replay_by_schedule=defaultdict(F)
            for _,acts,steps,p,q in records:
                x=0; ratio=F(1)
                for i,(a,v) in enumerate(zip(acts,steps)):
                    pi=accuracy if a==int(x==0) else 1-accuracy
                    ratio*=pi/actions[acts[:i],a]; x=(x+v)%3
                assert ratio==p/q
                replay_by_schedule[acts]+=q
                kl+=float(p)*log(float(ratio)); checked+=1
            assert abs(kl-info)<2e-12
            if accuracy==F(1,2): assert abs(info)<1e-14
            for t in (.01,.1,.5,1.):
                mgfs={s:open_mgf(s,t) for s in product((0,1),repeat=length)}
                replay=sum(float(q)*mgfs[s] for s,q in replay_by_schedule.items())
                direct=sum(float(q)*exp(t*sum(steps)) for _,_,steps,_,q in records)
                assert abs(replay-direct)<1e-11
                assert t*mean<=kl+log(max(mgfs.values()))+1e-12
    return checked


if __name__=='__main__':
    print(f'{run()} path likelihood ratios checked exactly, plus entropy budgets and 48 tilted current bounds.')
