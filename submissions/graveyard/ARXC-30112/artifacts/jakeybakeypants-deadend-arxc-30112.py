#!/usr/bin/env python3
# Global localization ambiguity in a symmetric 2D room (square, half-side 5 m, 360-beam ideal LiDAR).
# Compare scan at true pose vs scan from the pose rotated into each of the 3 symmetric-equivalent positions.
import math
H=5.0;B=360
def scan(x,y,th):
    out=[]
    for i in range(B):
        a=th+2*math.pi*i/B;dx,dy=math.cos(a),math.sin(a);t=1e9
        for wall,(d,p,q) in ((1,(dx,x,H)),(2,(dx,x,-H)),(3,(dy,y,H)),(4,(dy,y,-H))):
            if abs(d)>1e-12:
                s=(q-p)/d
                if s>0: t=min(t,s)
        out.append(t)
    return out
def rms(a,b): return math.sqrt(sum((u-v)**2 for u,v in zip(a,b))/len(a))
sigma=0.02
for (x,y) in ((0,0),(0.5,0),(1.0,0.5),(2.0,1.0)):
    s0=scan(x,y,0.3)
    # equivalent poses by 90deg rotation of the room about its center
    res=[]
    for k in (1,2,3):
        c,s=math.cos(k*math.pi/2),math.sin(k*math.pi/2)
        xr,yr=c*x-s*y,s*x+c*y
        res.append(rms(s0,scan(xr,yr,0.3)))   # same heading, rotated position
    # rotated position AND heading shifted by k*90deg is exactly identical scan by symmetry -> ambiguity count
    same=[rms(s0,scan(*( (math.cos(k*math.pi/2)*x-math.sin(k*math.pi/2)*y),(math.sin(k*math.pi/2)*x+math.cos(k*math.pi/2)*y),0.3+k*math.pi/2))) for k in (1,2,3)]
    print('pose(%.1f,%.1f) rms vs rotated-pos same-heading: %s | rms vs symmetric-equivalent pose: %s | indistinguishable at sigma=%.2f: %d'%(x,y,['%.3f'%r for r in res],['%.2e'%r for r in same],sigma,1+sum(r<sigma for r in same)))
