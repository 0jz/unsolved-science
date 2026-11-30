#!/usr/bin/env python3
# Does quadratic (sqrt) vote weighting fix plutocratic control vs token-weighted voting under Sybil splitting?
import random
def min_holders(w,frac=0.5):
    w=sorted(w,reverse=True);t=sum(w);s=0
    for i,x in enumerate(w,1):
        s+=x
        if s>frac*t: return i
n=1000
for alpha in (1.0,1.5,2.5):
    rng=random.Random(1)
    bal=[rng.paretovariate(alpha) for _ in range(n)]
    lin=min_holders(bal); quad=min_holders([x**0.5 for x in bal])
    # whale (largest) splits into k identities: sqrt weight grows by sqrt(k)
    big=max(bal); b2=[x for x in bal if x!=big]+[big/10]*10
    quad_split=min_holders([x**0.5 for x in b2])
    top_share_quad=max(x**0.5 for x in bal)/sum(x**0.5 for x in bal)
    top_share_quad_split=10*(big/10)**0.5/sum(x**0.5 for x in b2)
    print('alpha=%.1f 50%%-coalition size: token=%d sqrt=%d sqrt+10-way-split=%d | whale share sqrt=%.4f, after split=%.4f'%(alpha,lin,quad,quad_split,top_share_quad,top_share_quad_split))
