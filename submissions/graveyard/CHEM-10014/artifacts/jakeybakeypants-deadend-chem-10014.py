#!/usr/bin/env python3
# Energetic bar for enantioselective catalysis: ee = tanh(ddG/(2RT)) for two competing diastereomeric TSs.
import math
R=8.314462618e-3  # kJ/(mol K)
for T in (298.15,195.0):
    for ee in (0.5,0.9,0.99,0.999):
        dd=2*R*T*math.atanh(ee)
        print('T=%.2f K ee=%.3f ddG=%.3f kJ/mol (%.3f kcal/mol)'%(T,ee,dd,dd/4.184))
# thermal-noise view: ddG error of 1 kcal/mol at 298 K changes ee at ddG giving 99% ee
dd99=2*R*298.15*math.atanh(0.99)
for err in (-4.184,-2.0,2.0,4.184):
    print('ddG error %+.3f kJ/mol -> ee %.4f'%(err,math.tanh((dd99+err)/(2*R*298.15))))
