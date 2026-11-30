from math import comb
from fractions import Fraction as F
x,n,k,N=9,15,44,160
a,b=F(x,n),F(k-x,N-n)
p=sum(F(comb(k,t)*comb(N-k,n-t),comb(N,n)) for t in range(x,n+1))
assert a>b and F(9*110,6*35)==F(33,7)
print('Recommendation shares, strong and weak:',float(a),round(float(b),5))
print('Difference (pp); odds ratio; fixed-margin upper-tail p:',round(float(100*(a-b)),4),round(33/7,5),round(float(p),6))
