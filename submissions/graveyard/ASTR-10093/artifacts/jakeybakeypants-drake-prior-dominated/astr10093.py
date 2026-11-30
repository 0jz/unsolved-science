# Drake-equation Monte Carlo, N = R* fp ne fl fi fc L, log-uniform priors, fixed seed.
# Compare 'optimistic' vs 'wide' priors on the biological factors.
import random, math, statistics
random.seed(10093)
def lu(lo,hi): return 10**random.uniform(math.log10(lo),math.log10(hi))
def run(wide,n=200000):
    out=[]
    for _ in range(n):
        R=lu(1,100); fp=lu(0.1,1); ne=lu(0.1,1)
        fl=lu(1e-30,1) if wide else lu(0.1,1)
        fi=lu(1e-3,1) if wide else lu(0.01,1)
        fc=lu(1e-2,1) if wide else lu(0.01,1)
        L=lu(100,1e10)
        out.append(math.log10(R*fp*ne*fl*fi*fc*L))
    return sorted(out)
for name,w in (('narrow',False),('wide',True)):
    s=run(w); q=lambda p:s[int(p*len(s))]
    print(name,'log10N  p5=%.2f median=%.2f p95=%.2f  P(N<1)=%.3f'%(q(.05),q(.5),q(.95),sum(x<0 for x in s)/len(s)))
