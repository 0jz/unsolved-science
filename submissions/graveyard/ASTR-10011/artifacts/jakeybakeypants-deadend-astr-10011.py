#!/usr/bin/env python3
# Sensitivity of planetary-system outcomes: star(1) + 2 planets (1e-3 each) in 2D, G=1, leapfrog dt=0.005.
# Perturb planet-2 x by 1e-9 and track separation of the two runs, for several initial spacings (a2 with a1=1).
import math
def acc(p,m):
    n=len(m);a=[[0.0,0.0] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j:
                dx=p[j][0]-p[i][0];dy=p[j][1]-p[i][1];r3=(dx*dx+dy*dy+1e-12)**1.5
                a[i][0]+=m[j]*dx/r3;a[i][1]+=m[j]*dy/r3
    return a
def run(a2,eps,T=1000.0,dt=0.005):
    m=[1.0,1e-3,1e-3]
    p=[[0,0],[1.0,0],[-a2,0.0]];v=[[0,0],[0,1.0],[0,-math.sqrt(1.0/a2)]]
    p[2][0]+=eps
    a=acc(p,m);t=0;steps=int(T/dt)
    for _ in range(steps):
        for i in range(3):
            v[i][0]+=0.5*dt*a[i][0];v[i][1]+=0.5*dt*a[i][1];p[i][0]+=dt*v[i][0];p[i][1]+=dt*v[i][1]
        a=acc(p,m)
        for i in range(3):
            v[i][0]+=0.5*dt*a[i][0];v[i][1]+=0.5*dt*a[i][1]
    return [q[:] for q in p]
for a2 in (2.0,1.5,1.3,1.2):
    p0=run(a2,0.0);p1=run(a2,1e-9)
    d=math.hypot(p0[2][0]-p1[2][0],p0[2][1]-p1[2][1])
    print('a2=%.2f separation of perturbed planet-2 after t=1000: %.3e (initial 1e-9, growth x%.2e)'%(a2,d,d/1e-9))
