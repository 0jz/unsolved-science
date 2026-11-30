from math import sqrt,erfc,exp
def phi(z):return erfc(-z/sqrt(2))/2
target=exp(-2)
def finite(t):return phi((-1-t)/sqrt(t))+target*phi((t-1)/sqrt(t))
values=[finite(t) for t in (1,4,16)]
assert 0<values[0]<values[1]<values[2]<target
for t,p in zip((1,4,16),values):
    print('horizon',t,'finite probability',round(p,8),'relative missing stationary mass',round((target-p)/target,8))
