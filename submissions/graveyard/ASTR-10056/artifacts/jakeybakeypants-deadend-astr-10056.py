#!/usr/bin/env python3
# Statistical floor: recover power-law index a of p(m) ~ m^-a on [5,50] Msun from N masses (no measurement error).
import random, math
lo,hi=5.0,50.0
def sample(a,rng):
    u=rng.random();b=1-a
    return (lo**b+u*(hi**b-lo**b))**(1/b)
def mle(ms):
    # maximize log-likelihood over a by golden-section search
    S=sum(math.log(m) for m in ms);n=len(ms)
    def ll(a):
        b=1-a
        norm=math.log((hi**b-lo**b)/b)
        return -a*S-n*norm
    l,h=0.5,5.0;g=(math.sqrt(5)-1)/2
    for _ in range(80):
        c=h-g*(h-l);d=l+g*(h-l)
        if ll(c)>ll(d): h=d
        else: l=c
    return (l+h)/2
a0=2.3
for N in (10,30,100,300,1000):
    rng=random.Random(5);est=[mle([sample(a0,rng) for _ in range(N)]) for _ in range(300)]
    m=sum(est)/len(est);sd=math.sqrt(sum((e-m)**2 for e in est)/len(est))
    print('N=%4d  mean a_hat=%.3f  sd=%.3f  sd*sqrt(N)=%.2f'%(N,m,sd,sd*math.sqrt(N)))
