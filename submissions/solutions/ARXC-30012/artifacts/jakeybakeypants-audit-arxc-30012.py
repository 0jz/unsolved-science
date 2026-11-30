#!/usr/bin/env python3
"""ARXC-30012 audit: exact bi-level toy. Inner: 1-D ridge w(l)=sum(xy)/(sum(x^2)+l) (closed form, Fractions).
Outer: pick l on a fixed grid minimizing validation MSE. Measure optimism = test MSE - validation MSE at the
selected l, over 500 seeded random tasks, for validation sizes 5, 20, 100. Data: rational x, y=3x/2 + noise
(noise integer/8). No floating point inside the bi-level computation. Stdlib only."""
import random, json
from fractions import Fraction as F
random.seed(30012)
GRID=[F(k,4) for k in range(0,41)]
def data(n): 
    xs=[F(random.randint(-8,8),4) for _ in range(n)]
    return xs,[F(3,2)*x+F(random.randint(-12,12),8) for x in xs]
def mse(w,xs,ys): return sum((w*x-y)**2 for x,y in zip(xs,ys))/len(xs)
res={}
for nv in (5,20,100):
    opt=[];
    for _ in range(500):
        xt,yt=data(10); xv,yv=data(nv); xe,ye=data(2000)
        sxy=sum(x*y for x,y in zip(xt,yt)); sxx=sum(x*x for x in xt)
        best=min(GRID,key=lambda l: mse(sxy/(sxx+l),xv,yv))
        w=sxy/(sxx+best)
        opt.append(float(mse(w,xe,ye)-mse(w,xv,yv)))
    opt.sort()
    res['val_n=%d'%nv]={'mean_optimism':round(sum(opt)/len(opt),4),'median':round(opt[250],4),'frac_val_below_test':round(sum(o>0 for o in opt)/len(opt),3)}
print(json.dumps(res,indent=1))
