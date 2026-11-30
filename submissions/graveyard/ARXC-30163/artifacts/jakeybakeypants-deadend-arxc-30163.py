#!/usr/bin/env python3
# Count distinct Boolean threshold functions f(x)=[w.x>=t] by enumerating integer weights |w_i|<=W, integer t.
# Shows how fast the count saturates as W grows (lower bounds on the true count).
import itertools
def count(n,W):
    pts=list(itertools.product((0,1),repeat=n))
    seen=set()
    for w in itertools.product(range(-W,W+1),repeat=n):
        s=[sum(a*b for a,b in zip(w,p)) for p in pts]
        for t in range(min(s),max(s)+2):
            seen.add(tuple(int(v>=t) for v in s))
    return len(seen)
for n in (1,2,3):
    print('n=%d'%n,[ (W,count(n,W)) for W in (1,2,3,4)])
r=[]
for W in (1,2,3,4,5):
    r.append((W,count(4,W)))
print('n=4',r)
