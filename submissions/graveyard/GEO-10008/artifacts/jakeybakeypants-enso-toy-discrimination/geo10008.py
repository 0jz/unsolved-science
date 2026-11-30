# Can a 60-yr (720-month) record distinguish a noise-driven damped oscillator from a noisy self-sustained
# (Van der Pol) limit cycle, both with a ~4-yr period? Toy models, fixed seed, stdlib.
import random, math
random.seed(10008)
W=2*math.pi/48.0; dt=1.0; N=720; burn=600
def sim(kind,g=0.02,mu=0.04,sd=0.03,sv=0.01):
    x,v=0.1,0.0; out=[]
    for i in range(N+burn):
        if kind=='damped':   a=-2*g*v-W*W*x; s=sd
        else:                a=mu*(1-x*x)*v-W*W*x; s=sv   # mu=0.04 limit cycle amplitude ~2
        v+=a*dt+s*random.gauss(0,1)*math.sqrt(dt); x+=v*dt
        if i>=burn: out.append(x)
    return out
def acf(x,l):
    m=sum(x)/len(x); d=[a-m for a in x]
    return sum(d[i]*d[i+l] for i in range(len(d)-l))/sum(a*a for a in d)
def q(s,p): s=sorted(s); return s[int(p*len(s))]
R=400
for label,kw in (('strong limit cycle (g=0.02,mu=0.04,sd=0.03,sv=0.01)',dict()),
                 ('weak limit cycle  (g=0.01,mu=0.004,sd=0.03,sv=0.03)',dict(g=0.01,mu=0.004,sd=0.03,sv=0.03))):
    A=[acf(sim('damped',**kw),48) for _ in range(R)]; B=[acf(sim('vdp',**kw),48) for _ in range(R)]
    print(label)
    print('  ACF(lag 48) damped: p5=%.2f med=%.2f p95=%.2f'%(q(A,.05),q(A,.5),q(A,.95)))
    print('  ACF(lag 48) vdp   : p5=%.2f med=%.2f p95=%.2f'%(q(B,.05),q(B,.5),q(B,.95)))
    best=max((sum(a<t for a in A)+sum(b>=t for b in B))/(2*R) for t in [i/100 for i in range(-100,100)])
    print('  best single-threshold accuracy = %.3f'%best)
