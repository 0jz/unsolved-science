# Scale check for ARXP-30037 (non-BPS brane SUSY breaking, n=2 extra dims).
# Computes R(M_s) from M_Pl^2 = M_s^(2+n) R^n (n=2, reduced Planck mass) and
# tests whether the SUSY-breaking scale 1/R can match the dark-energy scale.
import math
hbarc_eV_m = 1.973269804e-7
MPl_eV = 2.435e27                    # reduced Planck mass
rhoL_eV4 = (2.25e-3) ** 4            # observed dark energy ~ (2.25 meV)^4
n = 2
for Ms_TeV in (1, 10, 100, 1000):
    Ms = Ms_TeV * 1e12
    R_invEV = (MPl_eV ** 2 / Ms ** (2 + n)) ** (1.0 / n)
    invR = 1.0 / R_invEV
    lam = invR ** 4 / (16 * math.pi ** 2)   # one-loop tower vacuum energy
    print(f"Ms={Ms_TeV:5d} TeV  R={R_invEV*hbarc_eV_m:.3e} m  1/R={invR:.3e} eV  "
          f"Lambda_1loop/rho_obs={lam/rhoL_eV4:.3e}")
R = 1 / 2.25e-3
Ms_req = (MPl_eV ** 2 / R ** 2) ** 0.25
print(f"Ms required for 1/R=2.25 meV (n=2): {Ms_req/1e12:.3f} TeV")
