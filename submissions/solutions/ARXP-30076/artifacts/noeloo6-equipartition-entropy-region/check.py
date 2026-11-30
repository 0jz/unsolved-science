"""Exact trigonometric integrals and independent discrete-quadrature checks."""
from fractions import Fraction as F
from math import cos, sin, pi, exp, log


def mul(a,b):
    out={}
    for k,v in a.items():
        for j,w in b.items():
            out[k+j]=out.get(k+j,0)+v*w
    return out


def factor(h,t):
    return {-h:t/2,0:F(1),h:t/2}


def exact_tests():
    # Real even densities. The imaginary parts vanish under phase reversal.
    tests=0
    for t in (F(-3,4),F(-1,3),F(1,7),F(2,3)):
        for action in (F(1,4),F(1),F(7,2)):
            for h in (2,4,6):
                density=factor(h,t)
                e1=mul(density,{-1:F(1,2),1:F(1,2)}).get(0,0)
                e2=mul(density,{-2:F(1,2),2:F(1,2)}).get(0,0)
                assert e1==0 and density[0]==1
                x2,y2=action*(1+e2),action*(1-e2)
                assert x2*y2==action**2*(1-(t/2 if h==2 else 0)**2)
                assert (x2*y2<action**2)==(h==2)
                tests+=1
    return tests


def grid_duality():
    # Atomic action law and discretized phases, used only as a numerical
    # check on conditional exponential tilting and its entropy cost.
    angles=[2*pi*j/128 for j in range(128)]
    action_weights=[(0.4,0.25),(1.2,0.5),(2.9,0.25)]
    features=[(0.0,0.0,0.8,0.0),(0.25,-0.3,-0.5,0.8),(-0.8,0.17,0.02,-0.4)]
    for lam in features:
        logz=kl=0.; totals=[0.]*4
        for j,p in action_weights:
            f=[((2*j)**.5*cos(a),(2*j)**.5*sin(a),j*cos(2*a),j*sin(2*a)) for a in angles]
            logs=[sum(x*y for x,y in zip(lam,q)) for q in f]
            z=sum(map(exp,logs))/len(f); logz+=p*log(z)
            for q,w in zip(f,logs):
                prob=exp(w)/(z*len(f))
                kl+=p*prob*log(prob*len(f))
                for i in range(4): totals[i]+=p*prob*q[i]
        assert abs(kl-(sum(x*y for x,y in zip(lam,totals))-logz))<1e-12
    return len(features)


if __name__=='__main__':
    print(f'{exact_tests()} exact action/harmonic witnesses and {grid_duality()} independent finite-grid entropy-duality checks passed.')
