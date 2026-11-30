from fractions import Fraction as F
u,mid,col,uni,post=23053,19553,13205,114006,5433
n=sum((u,mid,col,uni,post));assert n==175250
for desc,a,b in [('university+',uni+post,n),('college+',col+uni+post,n),('college+ among trained',col+uni+post,n-u)]:
 print(desc,round(float(100*F(a,b)),3),'percent')
print('Intermediate count gap vs 1106+12447:',mid-(1106+12447))
assert round(100*(uni+post)/n,2)==68.15 and mid-1106-12447==6000
