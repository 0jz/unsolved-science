"""All trees up to NMAX: which families equal {T : gamma_r = gamma_r2} / {gamma_r = gamma_R}?
 T_lit/F_lit : Amjadi et al. 2019 as printed.   T_fix/F_fix: O4/T4 forbidden at leaves and Def 2.6 with v exempt.
 H           : Cabrera-Martinez & Yero 2020 (gamma_r = gamma_{R2}; on trees gamma_{R2}=gamma_r2)."""
import sys, itertools, numpy as np, networkx as nx
from numba import njit
NMAX=int(sys.argv[1]); INF=99
@njit
def undef(pos,nb,n):
    r=0
    for x in range(n):
        if not (pos>>x)&1 and not nb[x]&pos: r|=1<<x
    return r
@njit
def run3(nb,n,ub):
    # returns gR,gW,gI, almost arrays, positivity arrays
    INF=99
    g=np.full(3,INF); aR=np.full(n,INF); aWl=np.full(n,INF); aWe=np.full(n,INF); nR=np.full(n,INF); nI=np.full(n,INF); tI=np.full(n,INF); near=np.full(n,INF)
    f=np.zeros(n,np.int64); N=3**n
    for code in range(N):
        c=code; w=0; pos=0; v2=0
        for i in range(n):
            d=c%3; c//=3; f[i]=d; w+=d
            if d: pos|=1<<i
            if d==2: v2|=1<<i
        if w>ub: continue
        badR=0; badI=0
        for v in range(n):
            if not (pos>>v)&1:
                if not nb[v]&v2:
                    badR|=1<<v
                    m=nb[v]&pos
                    if m==0 or (m&(m-1))==0: badI|=1<<v
        if badR==0:
            g[0]=min(g[0],w)
            for v in range(n):
                if f[v]: nR[v]=min(nR[v],w)
        if badR&(badR-1)==0:
            for v in range(n):
                if badR&~(1<<v)==0: aR[v]=min(aR[v],w)
        if badI==0:
            g[2]=min(g[2],w)
            for v in range(n):
                if f[v]: nI[v]=min(nI[v],w)
                if f[v]==2: tI[v]=min(tI[v],w)
        # WRDF: for each zero vertex v AND over defenders of "undef==0", and per exempt x the AND
        und0=undef(pos,nb,n)
        nog=0; cnt=0
        okx=(1<<n)-1   # x such that all zero v != x have a defender u with undef subset {x}
        for v in range(n):
            if (pos>>v)&1: continue
            good=False; ex=0
            for u in range(n):
                if (nb[v]>>u)&1 and f[u]:
                    p=pos|(1<<v)
                    if f[u]==1: p&=~(1<<u)
                    z=undef(p,nb,n)
                    if z==0:
                        good=True; break
                    if z&(z-1)==0: ex|=z
            if not good:
                nog|=1<<v; cnt+=1
                okx&=(ex|(1<<v))
                if okx==0 and cnt>1: break
        if nog==0: g[1]=min(g[1],w)
        for x in range(n):
            if nog&~(1<<x)==0: aWl[x]=min(aWl[x],w)
            if (okx>>x)&1: aWe[x]=min(aWe[x],w)
            # near-WRDF rel. to x (CMY): f dominating; every zero u != x near-protected rel. x; if f(x)=0 then x protected
            if und0==0 and (okx>>x)&1 and not (nog>>x)&1: near[x]=min(near[x],w)
    return g,aR,aWl,aWe,nR,nI,tI,near
@njit
def run4(nb,n,ub):
    INF=99; best=INF; a=np.full(n,INF); ne=np.full(n,INF)
    for code in range(4**n):
        A=0;B=0;c=code
        # bits: two per vertex
        w=0
        for i in range(n):
            d=c&3;c>>=2
            if d&1: A|=1<<i; w+=1
            if d&2: B|=1<<i; w+=1
        if w>ub: continue
        z=~(A|B); bad=0
        for v in range(n):
            if (z>>v)&1 and not (nb[v]&A and nb[v]&B):
                bad|=1<<v
                if bad&(bad-1): break
        if bad&(bad-1): continue
        if bad==0:
            best=min(best,w)
            for v in range(n):
                if not (z>>v)&1: ne[v]=min(ne[v],w)
                a[v]=min(a[v],w)
        else:
            for v in range(n):
                if bad==1<<v: a[v]=min(a[v],w)
    return best,a,ne
def masks(T):
    n=T.number_of_nodes(); return np.array([sum(1<<u for u in T[v]) for v in range(n)],dtype=np.int64)
def key(T):
    cs=nx.center(T)
    def enc(v,p): return '('+''.join(sorted(enc(u,v) for u in T[v] if u!=p))+')'
    if len(cs)==1: return 'c'+enc(cs[0],None)
    a,b=cs; return 'e'+''.join(sorted((enc(a,b),enc(b,a))))
wcache={}
def gw_small(T):
    n=T.number_of_nodes()
    if n==0: return 0
    T=nx.convert_node_labels_to_integers(T); k=(n,key(T))
    if k not in wcache: wcache[k]=int(run3(masks(T),n,n)[0][1])
    return wcache[k]
def gw_forest(T):
    return sum(gw_small(T.subgraph(c)) for c in nx.connected_components(T))
def add(fam,T,es):
    H=T.copy(); H.add_edges_from(es); fam.setdefault(H.number_of_nodes(),set()).add(key(H))
P3=key(nx.path_graph(3)); names=['T_lit','F_lit','T_fix','F_fix','H']
fam={v:{3:{P3}} for v in names}
for n in range(3,NMAX+1):
    eqT=set();eqF=set()
    for T in nx.nonisomorphic_trees(n):
        T=nx.convert_node_labels_to_integers(T); nb=masks(T); k=key(T)
        (gR,gW,gI),aR,aWl,aWe,nR,nI,tI,near=run3(nb,n,n)
        wcache[(n,k)]=int(gW)
        # gamma_r2 = gamma_{R2} on trees (Chellali et al. 2016); run4 recomputes it directly
        g2,a2,ne=run4(nb,n,int(gI))
        assert gW<=gI==g2<=gR,(gW,gI,g2,gR)
        if gW==g2: eqT.add(k)
        if gW==gR: eqF.add(k)
        L=[sum(1 for u in T[v] if T.degree(u)==1) for v in range(n)]
        for nm in names[:4]:
            if k not in fam[nm].get(n,()): continue
            isT=nm[0]=='T'; lit=nm.endswith('lit'); F=fam[nm]
            for x in range(n):
                WA=(a2[x]==g2) if isT else (aR[x]==gR); WN=(ne[x]==g2) if isT else (nR[x]==gR)
                W2=(aWl if lit else aWe)[x]==gW
                if L[x]>=2: add(F,T,[(x,n)])
                if WN: add(F,T,[(x,n),(n,n+1)])
                if WA and W2: add(F,T,[(x,n),(n,n+1),(n,n+2)])
                if L[x]==0 and any(L[u]>=2 for u in T[x]) and (lit or T.degree(x)>1): add(F,T,[(x,n)])
                add(F,T,[(x,n),(n,n+1),(n+1,n+2),(n+1,n+3)])
        if k in fam['H'].get(n,()):
            F=fam['H']
            for x in range(n):
                add(F,T,[(x,n),(n,n+1),(n+1,n+2),(n+1,n+3)])
                ns=near[x]==gW
                if ns: add(F,T,[(x,n),(n,n+1),(n,n+2),(n+2,n+3),(n+2,n+4)])
                if L[x]>0 and tI[x]==gI: add(F,T,[(x,n)])
                if ns and nI[x]==gI: add(F,T,[(x,n),(n,n+1)])
                S=T.copy(); S.remove_node(x)
                if gw_forest(S)>=gW: add(F,T,[(x,n),(n,n+1),(n,n+2)])
    for nm in names:
        S=fam[nm].get(n,set()); E_=eqF if nm[0]=='F' else eqT
        print(n,nm,'trees with equality',len(E_),'family',len(S),'MATCH' if S==E_ else f'missing {len(E_-S)} {sorted(E_-S)[:2]} extra {len(S-E_)} {sorted(S-E_)[:2]}',flush=True)
