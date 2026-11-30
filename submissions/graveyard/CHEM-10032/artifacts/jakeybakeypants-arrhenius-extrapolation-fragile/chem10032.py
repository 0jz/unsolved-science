# Arrhenius extrapolation of MOF hydrolysis lifetime from accelerated tests (100-140 C) to 25 C. Fixed seed, stdlib.
import random, math, statistics
random.seed(10032)
R=8.314; T=[373.15,383.15,393.15,403.15,413.15]; T0=298.15
def lifetime(Ea,lnA,T): return math.exp(Ea/(R*T)-lnA)
def fit(xs,ys):
    mx=statistics.fmean(xs); my=statistics.fmean(ys)
    b=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs); return my-b*mx,b
Ea=80e3; lnA=Ea/(R*T[0])-math.log(10.0)   # tau(100C)=10 h
true25=lifetime(Ea,lnA,T0)
for sig in (0.1,0.3):
    ests=[]
    for _ in range(5000):
        ys=[math.log(lifetime(Ea,lnA,t))+random.gauss(0,sig) for t in T]
        a,b=fit([1/t for t in T],ys); ests.append(a+b/T0)
    r=sorted(math.exp(e)/true25 for e in ests)
    print('noise=%.1f  true tau25=%.3e h  extrapolated/true: p5=%.2f median=%.2f p95=%.2f'%(sig,true25,r[250],r[2500],r[4750]))
# mechanism change below 100C: Ea falls from 80 to 60 kJ/mol, invisible in the fitted range
Ea2=60e3; lnA2=Ea2/(R*T[0])-math.log(10.0)
print('true tau25 if Ea=60 kJ/mol (same 100C anchor): %.3e h, ratio to 80 kJ/mol case %.2e'%(lifetime(Ea2,lnA2,T0),lifetime(Ea2,lnA2,T0)/true25))
