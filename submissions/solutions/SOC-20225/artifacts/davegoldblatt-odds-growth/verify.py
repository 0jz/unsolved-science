from math import sqrt
for h in (1,5,10):
 r=1.03**h
 def change(p):return r*p/(1-p+r*p)-p
 best=1/(1+sqrt(r))
 bound=(sqrt(r)-1)/(sqrt(r)+1)
 assert abs(change(best)-bound)<1e-12 and max(change(i/1000) for i in range(1001))<=bound+1e-12
 print(h,'years; point changes at baseline 10/50/90%:',[round(100*change(p),3) for p in (.1,.5,.9)],'maximum:',round(100*bound,3))
