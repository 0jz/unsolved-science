import math, random
from fractions import Fraction

# Pure-stdlib reproduction (no scipy/numpy needed).
G = 4.30091e-6          # kpc (km/s)^2 / Msun
M_BAR, A = 6.0e10, 3.0  # Plummer-like baryonic mass (Msun) and scale length (kpc)
radii = [0.5 * k for k in range(1, 41)]

def vbar2(R):
    # baryonic circular-speed^2 for a Plummer sphere: G M R^2 / (R^2 + a^2)^(3/2)
    return G * M_BAR * R * R / (R * R + A * A) ** 1.5

def vobs2(R):
    return (220.0 * math.tanh(R)) ** 2   # synthetic flat-ish 'observed' curve

Gf = Fraction(G)

def dm_fit(vo2, vb2, R):
    # 'dark matter' hypothesis: choose M_DM(<R) = R (vo^2 - vb^2) / G
    Mdm = Fraction(R) * (vo2 - vb2) / Gf
    resid = vb2 + Gf * Mdm / Fraction(R) - vo2   # exact rational arithmetic
    return Mdm, resid

def mg_fit(vo2, vb2):
    # 'modified gravity' hypothesis: g = nu * g_N with nu = vo^2 / vb^2
    nu = vo2 / vb2
    return nu, vb2 * nu - vo2

zero_dm = zero_mg = nonneg = 0
for R in radii:
    vb2 = Fraction(vbar2(R)); vo2 = Fraction(vobs2(R))
    Mdm, r1 = dm_fit(vo2, vb2, R)
    nu, r2 = mg_fit(vo2, vb2)
    zero_dm += (r1 == 0); zero_mg += (r2 == 0); nonneg += (Mdm >= 0)
print(f"Synthetic curve, {len(radii)} radii: exact-zero residual, DM hypothesis = {zero_dm}/{len(radii)}, "
      f"modified-gravity hypothesis = {zero_mg}/{len(radii)}")
print(f"DM profile has M>=0 at only {nonneg}/{len(radii)} radii (nonnegativity is NOT required by the spec, "
      f"yet the exact check still passes)")

# Arbitrary random 'observations': the 'zero approximation' check passes for every one
random.seed(1)
trials = 200
ok_both = 0
for _ in range(trials):
    ok = True
    for R in radii:
        vo2 = Fraction(random.uniform(10, 400) ** 2)
        vb2 = Fraction(vbar2(R))
        ok = ok and (dm_fit(vo2, vb2, R)[1] == 0) and (mg_fit(vo2, vb2)[1] == 0)
    ok_both += ok
print(f"Random unphysical noise curves: {ok_both}/{trials} 'verified exactly' by BOTH mutually exclusive hypotheses")
print("=> an exact_numeric_verifier (zero approximation) is satisfied tautologically by any fit; "
      "it cannot discriminate dark matter from 'something else' or from noise.")
