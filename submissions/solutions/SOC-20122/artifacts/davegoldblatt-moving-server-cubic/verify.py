from fractions import Fraction as F
lo,hi=F(0),F(1)
f=lambda x:x**3+3*x-1
for _ in range(50):
 m=(lo+hi)/2
 if f(m)>0:hi=m
 else:lo=m
assert f(lo)<=0<=f(hi) and F(33,1000)<lo**3<hi**3<F(34,1000)
print('c/b bracket:',float(lo),float(hi))
print('Relative gain percent:',round(100*float(lo**3),7),'to',round(100*float(hi**3),7))
