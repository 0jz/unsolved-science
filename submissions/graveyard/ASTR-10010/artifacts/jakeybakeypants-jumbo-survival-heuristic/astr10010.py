# Heuristic flyby-disruption lifetime of a Jupiter-mass binary (1 MJ + 1 MJ) in a dense young cluster.
# Assumption (heuristic, not N-body): an encounter with pericentre < 3a disrupts a soft binary; gravitational focusing ignored.
import math
G=6.674e-11; MJ=1.898e27; Msun=1.989e30; AU=1.496e11; pc=3.0857e16; Myr=3.156e13
for a_au in (30,100,300):
    a=a_au*AU; Eb=G*MJ*MJ/(2*a)
    v=2e3; Ek=0.5*0.5*Msun*v*v   # reduced-mass-scale kinetic energy of a 0.5 Msun flyby at 2 km/s
    hard=Eb/Ek
    for n in (1e3,1e4,1e5):      # stars per pc^3
        sigma=math.pi*(3*a/pc)**2
        rate=n*sigma*(v/pc*Myr)  # per Myr
        print('a=%3d AU  n=%.0e pc^-3  Eb/Ek=%.1e  disruption time = %.2f Myr'%(a_au,n,hard,1/rate))
