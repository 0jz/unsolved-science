# Bridge validator-set compromise probability: P(at least t of n validators compromised).
# Independent model (Binomial) vs correlated model (Beta-Binomial) with the SAME mean compromise probability p.
from math import comb, lgamma, exp
def binom_tail(n,t,p): return sum(comb(n,k)*p**k*(1-p)**(n-k) for k in range(t,n+1))
def lbeta(a,b): return lgamma(a)+lgamma(b)-lgamma(a+b)
def bb_tail(n,t,p,rho):   # rho = intra-class correlation, a+b = (1-rho)/rho
    s=(1-rho)/rho; a=p*s; b=(1-p)*s
    return sum(comb(n,k)*exp(lbeta(k+a,n-k+b)-lbeta(a,b)) for k in range(t,n+1))
n,t=9,5
for p in (0.01,0.05):
    ind=binom_tail(n,t,p)
    print('n=%d t=%d p=%.2f  independent: %.3e'%(n,t,p,ind))
    for rho in (0.05,0.2,0.5):
        c=bb_tail(n,t,p,rho); print('      rho=%.2f correlated: %.3e  ratio=%.1fx'%(rho,c,c/ind))
