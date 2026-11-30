from fractions import Fraction as F
N=[10,20,30,50,100]
for lam,xs in [('0.7','1.0912 1.0068 .9880 1.0243 .8825'),('0.9','4.9676 4.5711 4.4835 4.4857 4.2606'),('0.95','11.8948 10.7204 10.2907 9.9708 9.4035')]:
 l=F(lam);lim=l*l/(2*(1-l));res=[F(x)-lim for x in xs.split()]
 print(lam,'increasing N-steps:',[(N[j],N[j+1]) for j in range(4) if res[j+1]>res[j]],'relative excess at N=100 (%):',round(float(100*res[-1]/lim),3))
