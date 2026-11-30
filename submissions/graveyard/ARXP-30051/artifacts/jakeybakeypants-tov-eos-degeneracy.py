import math
G=2.0
def eps(P,K): rho=(P/K)**(1/G); return rho+P/(G-1)
def tov(rho_c,K,h=1e-3):
    P=K*rho_c**G; m=0.0; r=1e-6
    while P>1e-14*K*rho_c**G:
        e=eps(P,K)
        def f(r,m,P):
            e=eps(max(P,0),K)
            dP=-(e+P)*(m+4*math.pi*r**3*P)/(r*(r-2*m))
            return 4*math.pi*r*r*e,dP
        dm1,dP1=f(r,m,P)
        dr=h*max(1.0,r)*0.5
        dm2,dP2=f(r+dr/2,m+dm1*dr/2,P+dP1*dr/2)
        dm3,dP3=f(r+dr/2,m+dm2*dr/2,P+dP2*dr/2)
        dm4,dP4=f(r+dr,m+dm3*dr,P+dP3*dr)
        m+=dr*(dm1+2*dm2+2*dm3+dm4)/6; P+=dr*(dP1+2*dP2+2*dP3+dP4)/6; r+=dr
    return m,r*1.4766  # km per Msun
for K in (80,100,120):
    best=(0,0,0)
    for i in range(1,60):
        rc=1e-4*1.12**i*(100/K)
        m,R=tov(rc,K)
        if m>best[0]: best=(m,R,rc)
    print('K=%d Mmax=%.3f Msun R=%.2f km'%(K,best[0],best[1]))
# degeneracy: mass 1.4 Msun radius for each K on the stable branch
for K in (80,100,120):
    lo,hi=1e-5*(100/K),(2e-3)*(100/K)
    for _ in range(40):
        mid=(lo*hi)**.5
        if tov(mid,K)[0]<1.4: lo=mid
        else: hi=mid
    print('K=%d R(1.4Msun)=%.2f km'%(K,tov(lo,K)[1]))
