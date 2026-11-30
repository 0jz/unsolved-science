# CHEM-10011: how big an effect is needed to explain "on-water" acceleration?
# (1) Transition-state theory: k2/k1 = exp(-ddG/RT)  ->  ddG for a given acceleration.
# (2) Pure confinement toy: bimolecular rate ~ k*[A][B]; if reactants are confined from a
#     bulk 1 M organic phase into an interfacial layer of thickness d at the same number
#     density gain f, rate gain is f^2 (two reactants) -> f needed for a given acceleration.
import math
R = 1.987204e-3  # kcal/(mol K)
T = 298.15
RT = R * T
print(f"RT = {RT:.4f} kcal/mol at {T} K")
print("acceleration  ddG(kcal/mol)  ddG(kJ/mol)  concentration gain f=sqrt(accel)")
for acc in (2, 10, 100, 1e3, 1e4, 1e6):
    dd = RT * math.log(acc)
    print(f"{acc:10.0e}  {dd:8.3f}      {dd*4.184:8.3f}      {math.sqrt(acc):9.1f}")
