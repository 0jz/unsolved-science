# XXX ring H = sum S_i.S_{i+1}, Sz=0 sector, Lanczos (stdlib). By translation invariance <S_i.S_{i+1}> = E0/N.
import math, random
def build(N):
    st=[s for s in range(1<<N) if bin(s).count('1')==N//2]
    idx={s:i for i,s in enumerate(st)}
    return st,idx
def Hv(N,st,idx,v):
    w=[0.0]*len(st)
    for i,s in enumerate(st):
        x=v[i]; d=0.0
        for j in range(N):
            k=(j+1)%N
            if ((s>>j)&1)==((s>>k)&1): d+=0.25
            else:
                d-=0.25
                t=s^(1<<j)^(1<<k)
                w[idx[t]]+=0.5*x
        w[i]+=d*x
    return w
def lanczos(N,m=80):
    st,idx=build(N); random.seed(1)
    v=[random.random()-.5 for _ in st]; n=math.sqrt(sum(x*x for x in v)); v=[x/n for x in v]
    vp=[0.0]*len(v); al=[];be=[];b=0.0; basis=[v]
    for it in range(m):
        w=Hv(N,st,idx,v); a=sum(x*y for x,y in zip(w,v)); al.append(a)
        w=[x-a*y-b*z for x,y,z in zip(w,v,vp)]
        for u in basis: 
            c=sum(x*y for x,y in zip(w,u)); w=[x-c*y for x,y in zip(w,u)]
        b=math.sqrt(sum(x*x for x in w))
        if b<1e-10: break
        be.append(b); vp=v; v=[x/b for x in w]; basis.append(v)
    return al,be[:len(al)-1]
def mineig(al,be):
    def cnt(x):
        c=0;q=al[0]-x
        if q<0:c+=1
        for i in range(1,len(al)):
            q=al[i]-x-be[i-1]**2/(q if q!=0 else 1e-300)
            if q<0:c+=1
        return c
    lo=min(al)-2*max(be+[1]);hi=max(al)+2*max(be+[1])
    for _ in range(200):
        mid=(lo+hi)/2
        if cnt(mid)>=1: hi=mid
        else: lo=mid
    return (lo+hi)/2
exact=0.25-math.log(2)
print('thermodynamic <S.S>_nn = 1/4 - ln2 = %.10f'%exact)
for N in (6,8,10,12,14):
    e=mineig(*lanczos(N))/N
    print('N=%d  <S.S>_nn=%.10f  err=%.3e'%(N,e,e-exact))
